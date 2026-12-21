/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Abstract.Basic
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.Category.TopCat.Limits.Products

/-!
# Attaching the classical skeleta of a CW complex

The characteristic maps of a classical relative CW complex give actual cellular attachment
squares in topological spaces, including the empty boundary of a zero-cell. The stages below
start at the base and use the given cell labels, not the cells of a replacement space.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0,
  “Cell Complexes”, pp. 5–7, and Appendix, Proposition A.2, p. 521. Page numbers here
  are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits HomotopicalAlgebra Set Metric

universe u v

namespace Topology.RelCWComplex
namespace SkeletalAttachment

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

-- Change the norm on the model cell, keeping track of the entire boundary.
private theorem exists_chart (n : ℕ) : ∃ h : V n ≃ₜ E n,
    h '' closedBall 0 1 = closedBall 0 1 ∧ h '' sphere 0 1 = sphere 0 1 := by
  let L : V n ≃L[ℝ] E n := ContinuousLinearEquiv.ofFinrankEq (by simp [V, E])
  let K := L '' closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall (0 : V n) 1).image L.continuous
  have hi : (interior K).Nonempty := by
    change (interior (L.toHomeomorph '' closedBall 0 1)).Nonempty
    rw [← L.toHomeomorph.image_interior, interior_closedBall _ one_ne_zero]
    exact (nonempty_ball.mpr zero_lt_one).image _
  obtain ⟨e, _, hb, hs⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    ((convex_closedBall (0 : V n) 1).linear_image L.toLinearMap) hi hK.isBounded
  change e '' closure K = _ at hb
  rw [hK.isClosed.closure_eq] at hb
  refine ⟨L.toHomeomorph.trans e, ?_, ?_⟩
  · change (e ∘ L) '' _ = _; rw [image_comp]; exact hb
  · change (e ∘ L.toHomeomorph) '' _ = _
    rw [image_comp, ← frontier_closedBall (0 : V n) one_ne_zero, L.toHomeomorph.image_frontier]
    exact hs

private def chart (n : ℕ) := (exists_chart n).choose
private def diskChart (n : ℕ) : (closedBall (0 : V n) 1) ≃ₜ TopCat.disk.{u} n :=
  ((chart n).image _).trans ((Homeomorph.setCongr (exists_chart n).choose_spec.1).trans
    Homeomorph.ulift.symm)
private def sphereChart (n : ℕ) : (sphere (0 : V n) 1) ≃ₜ TopCat.diskBoundary.{u} n :=
  ((chart n).image _).trans ((Homeomorph.setCongr (exists_chart n).choose_spec.2).trans
    Homeomorph.ulift.symm)

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

-- A point of stage n is in the base or in a cell of dimension strictly less than n.
abbrev stage (n : ℕ) : TopCat.{u} := TopCat.of (skeletonLT C n : Set X)

-- Inclusions between the actual skeleta.
def inclusion {m n : ℕ} (h : m ≤ n) : stage C m ⟶ stage C n :=
  TopCat.ofHom ⟨Set.inclusion (skeletonLT_mono (by exact_mod_cast h)), continuous_inclusion _⟩

private abbrev cubeMap (n : ℕ) (i : cell C n) : C(closedBall (0 : V n) 1, X) :=
  ⟨fun z ↦ map n i z.val, (continuousOn n i).domRestrict⟩

-- Evaluate the chosen characteristic map of a round disk after changing norms.
def characteristic (n : ℕ) (i : cell C n) : TopCat.disk n ⟶ stage C (n + 1) :=
  TopCat.ofHom ⟨fun d ↦ ⟨cubeMap C n i ((diskChart n).symm d),
    closedCell_subset_skeletonLT n i ⟨_, ((diskChart n).symm d).2, rfl⟩⟩,
    ((cubeMap C n i).continuous.comp (diskChart n).symm.continuous).subtype_mk _⟩

-- Evaluate the same characteristic map on its boundary, landing in the preceding skeleton.
def attaching (n : ℕ) (i : cell C n) : TopCat.diskBoundary n ⟶ stage C n :=
  TopCat.ofHom ⟨fun d ↦ ⟨map n i ((sphereChart n).symm d).val,
    cellFrontier_subset_skeletonLT n i ⟨_, ((sphereChart n).symm d).2, rfl⟩⟩,
    (((continuousOn n i).mono sphere_subset_closedBall).domRestrict.comp
      (sphereChart n).symm.continuous).subtype_mk _⟩

private theorem face (n : ℕ) (i : cell C n) (z : TopCat.diskBoundary.{u} n) :
    inclusion C n.le_succ (attaching C n i z) =
      characteristic C n i (TopCat.diskBoundaryInclusion n z) := by
  apply Subtype.ext; apply congrArg (map n i); rfl

-- The subspace topology on the full carrier is final for the base and the classical disks.
private theorem continuous_carrier {Z : Type v} [TopologicalSpace Z] (f : C → Z)
    (hD : Continuous (fun z : D ↦ f ⟨z.val, base_subset_complex z.2⟩))
    (h : ∀ n (i : cell C n), Continuous (fun z : closedBall (0 : V n) 1 ↦
      f ⟨cubeMap C n i z, closedCell_subset_complex n i ⟨_, z.2, rfl⟩⟩)) : Continuous f := by
  apply continuous_iff_isClosed.mpr; intro U hU
  let T := Subtype.val '' (f ⁻¹' U)
  have ht : T ⊆ C := fun _ ⟨x, _, he⟩ ↦ he ▸ x.2
  have mem {x : X} (hx : x ∈ C) : x ∈ T ↔ f ⟨x, hx⟩ ∈ U := by
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hw; exact ⟨⟨x, hx⟩, hw, rfl⟩
  have hc : IsClosed T := by
    apply (closed C T ht).mpr
    constructor
    · intro n i
      let d (z : closedBall (0 : V n) 1) : C :=
        ⟨cubeMap C n i z, closedCell_subset_complex n i ⟨_, z.2, rfl⟩⟩
      have e : cubeMap C n i '' ((f ∘ d) ⁻¹' U) = T ∩ closedCell n i := by
        ext x; constructor
        · rintro ⟨z, hz, rfl⟩; exact ⟨(mem (d z).2).mpr hz, ⟨_, z.2, rfl⟩⟩
        · rintro ⟨hx, z, hz, rfl⟩; exact ⟨⟨z, hz⟩, (mem _).mp hx, rfl⟩
      rw [← e]; exact ((hU.preimage (h n i)).isCompact.image (cubeMap C n i).continuous).isClosed
    · have e : Subtype.val '' ((fun z : D ↦ f ⟨z.val, base_subset_complex z.2⟩) ⁻¹' U) = T ∩ D := by
        ext x; constructor
        · rintro ⟨z, hz, rfl⟩; exact ⟨(mem _).mpr hz, z.2⟩
        · rintro ⟨hx, hd⟩; exact ⟨⟨x, hd⟩, (mem _).mp hx, rfl⟩
      rw [← e]; exact (isClosedBase C).isClosedEmbedding_subtypeVal.isClosedMap _ (hU.preimage hD)
  exact (show Subtype.val ⁻¹' T = f ⁻¹' U from Set.ext fun x ↦ mem x.2) ▸
    hc.preimage continuous_subtype_val

private theorem stage_continuous {Z : Type v} [TopologicalSpace Z] (n : ℕ)
    (f : stage C (n + 1) → Z) (ho : Continuous (f ∘ inclusion C n.le_succ))
    (hd : ∀ i, Continuous (f ∘ characteristic C n i)) : Continuous f := by
  apply continuous_carrier (skeletonLT C (n + 1) : Set X) f
  · exact ho.comp ((continuous_subtype_val).subtype_mk
      (fun z : D ↦ (skeletonLT C n).base_subset z.2))
  · intro m i
    obtain ⟨i, hi⟩ := i
    have hm : m < n + 1 := by
      have hm : (m : ℕ∞) < (n : ℕ∞) + 1 := by simpa [skeletonLT_I] using hi
      exact_mod_cast hm
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hm | rfl
    · let d : C(closedBall (0 : V m) 1, stage C n) := ⟨fun z ↦ ⟨map m i z.val,
        skeletonLT_mono (show ((m : ℕ∞) + 1) ≤ (n : ℕ∞) by exact_mod_cast hm)
          (closedCell_subset_skeletonLT m i ⟨_, z.2, rfl⟩)⟩,
        (cubeMap C m i).continuous.subtype_mk _⟩
      exact ho.comp d.continuous
    · have hc := (hd i).comp (diskChart.{u} m).continuous
      convert hc using 1; funext z; apply congrArg f; apply Subtype.ext
      change map m i z.val = map m i ((diskChart.{u} m).symm (diskChart m z)).val
      rw [Homeomorph.symm_apply_apply]

private abbrev Pieces (n : ℕ) := stage C n ⊕ (Σ _ : cell C n, TopCat.disk.{u} n)
private def attachMap (n : ℕ) : Pieces C n → stage C (n + 1) :=
  Sum.elim (inclusion C n.le_succ) (fun d ↦ characteristic C n d.1 d.2)

private theorem onto (n : ℕ) : Function.Surjective (attachMap C n) := by
  rintro ⟨x, hx⟩
  have hU := skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ (C := C) n
  rcases hU ▸ hx with hx | hx
  · exact ⟨.inl ⟨x, hx⟩, rfl⟩
  · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hx
    refine ⟨.inr ⟨i, diskChart n ⟨z, hz⟩⟩, Subtype.ext ?_⟩
    change map n i ((diskChart n).symm (diskChart n _)).val = _
    rw [Homeomorph.symm_apply_apply]

private theorem boundary_of_old {n : ℕ} (i : cell C n) (z : TopCat.disk.{u} n)
    (h : (characteristic C n i z).val ∈ (skeletonLT C n : Set X)) :
    ∃ a : TopCat.diskBoundary.{u} n, TopCat.diskBoundaryInclusion n a = z := by
  let d := (diskChart n).symm z
  have hs : d.val ∈ sphere 0 1 := by
    by_contra hn
    have hb : d.val ∈ ball 0 1 := lt_of_le_of_ne d.property hn
    exact (disjoint_skeletonLT_openCell (C := C) (j := i) le_rfl).notMem_of_mem_left h
      (mem_image_of_mem _ hb)
  exact ⟨sphereChart n ⟨d.val, hs⟩, (diskChart n).apply_symm_apply z⟩

private theorem interior_inj {n : ℕ} {i j : cell C n} {z t : TopCat.disk.{u} n}
    (h : characteristic C n i z = characteristic C n j t)
    (hout : (characteristic C n i z).val ∉ (skeletonLT C n : Set X)) :
    (⟨i, z⟩ : Σ _ : cell C n, TopCat.disk n) = ⟨j, t⟩ := by
  have inside (k : cell C n) (p : TopCat.disk.{u} n)
      (hp : (characteristic C n k p).val ∉ (skeletonLT C n : Set X)) :
      ((diskChart n).symm p).val ∈ ball 0 1 := by
    change dist _ 0 < 1
    refine lt_of_le_of_ne (show dist _ 0 ≤ 1 from ((diskChart n).symm p).2) (fun hs ↦ hp ?_)
    exact cellFrontier_subset_skeletonLT n k ⟨_, hs, rfl⟩
  have hz := inside i z hout
  have ht := inside j t (h ▸ hout)
  have e : map n i ((diskChart n).symm z).val = map n j ((diskChart n).symm t).val :=
    congrArg (fun x : stage C (n + 1) ↦ x.val) h
  have he : i = j := by
    by_contra hn
    exact (disjoint_openCell_of_ne (fun he ↦ hn (sigma_mk_injective he))).notMem_of_mem_left
      (mem_image_of_mem (map n i) hz) (e ▸ mem_image_of_mem (map n j) ht)
  subst j
  apply congrArg (Sigma.mk i); apply (diskChart n).symm.injective; apply Subtype.ext
  exact (map n i).injOn (by rwa [source_eq]) (by rwa [source_eq]) e

-- Equality of values on the attaching spheres is the only gluing condition.
private theorem compatible {n : ℕ} {Z : TopCat.{u}} (a : stage C n ⟶ Z)
    (d : cell C n → (TopCat.disk n ⟶ Z))
    (h : ∀ i z, a (attaching C n i z) = d i (TopCat.diskBoundaryInclusion n z)) :
    ∀ p q, attachMap C n p = attachMap C n q →
      Sum.elim a (fun t ↦ d t.1 t.2) p = Sum.elim a (fun t ↦ d t.1 t.2) q := by
  have cross (x : stage C n) (i : cell C n) (z : TopCat.disk.{u} n)
      (he : inclusion C n.le_succ x = characteristic C n i z) : a x = d i z := by
    obtain ⟨b, rfl⟩ := boundary_of_old C i z (he ▸ x.2)
    have ex : x = attaching C n i b := Subtype.ext
      (congrArg (fun x : stage C (n + 1) ↦ x.val) (he.trans (face C n i b).symm))
    exact (congrArg a ex).trans (h i b)
  intro p q he; cases p with
  | inl x => cases q with
    | inl y => exact congrArg a (Subtype.ext (congrArg (fun z : stage C (n + 1) ↦ z.val) he))
    | inr t => exact cross x t.1 t.2 he
  | inr u => cases q with
    | inl y => exact (cross y u.1 u.2 he.symm).symm
    | inr t =>
      by_cases ho : (characteristic C n u.1 u.2).val ∈ (skeletonLT C n : Set X)
      · let x : stage C n := ⟨_, ho⟩
        exact (cross x u.1 u.2 rfl).symm.trans (cross x t.1 t.2 he)
      · exact congrArg (fun p : Σ _ : cell C n, TopCat.disk.{u} n ↦ d p.1 p.2)
          (interior_inj C he ho)

private def familyMap (n : ℕ) {Z W : TopCat.{u}} (f : W ⟶ Z) :
    TopCat.of (Σ _ : cell C n, W) ⟶ TopCat.of (Σ _ : cell C n, Z) :=
  TopCat.ofHom ⟨fun z ↦ ⟨z.1, f z.2⟩,
    continuous_sigma fun _ ↦ continuous_sigmaMk.comp f.hom.continuous⟩

private def familyDesc (n : ℕ) {Z W : TopCat.{u}} (f : cell C n → (W ⟶ Z)) :
    TopCat.of (Σ _ : cell C n, W) ⟶ Z :=
  TopCat.ofHom ⟨fun z ↦ f z.1 z.2, continuous_sigma fun i ↦ (f i).hom.continuous⟩

private theorem square (n : ℕ) : IsPushout (familyDesc C n (attaching C n))
    (familyMap C n (TopCat.diskBoundaryInclusion n)) (inclusion C n.le_succ)
    (familyDesc C n (characteristic C n)) := by
  classical
  apply IsPushout.mk' (ConcreteCategory.hom_ext _ _ fun z ↦ face C n z.1 z.2)
  · intro Z φ ψ ho hd; apply ConcreteCategory.hom_ext; intro x
    obtain ⟨p, rfl⟩ := onto C n x
    cases p with
    | inl p => exact ConcreteCategory.congr_hom ho p
    | inr p => exact ConcreteCategory.congr_hom hd p
  · intro Z a b h
    let d (i : cell C n) := TopCat.sigmaι (fun _ : cell C n ↦ TopCat.disk.{u} n) i ≫ b
    let g : Pieces C n → Z := Sum.elim a (fun t ↦ d t.1 t.2)
    let l := g ∘ Function.surjInv (onto C n)
    have hl (p : Pieces C n) : l (attachMap C n p) = g p :=
      compatible C a d (fun i z ↦ ConcreteCategory.congr_hom h ⟨i, z⟩) _ p
        (Function.surjInv_eq (onto C n) _)
    have hc : Continuous l := by
      apply stage_continuous C n l
      · exact a.hom.continuous.congr (fun z ↦ (hl (.inl z)).symm)
      · intro i; exact (d i).hom.continuous.congr (fun z ↦ (hl (.inr ⟨i, z⟩)).symm)
    exact ⟨TopCat.ofHom ⟨l, hc⟩, ConcreteCategory.hom_ext _ _ (fun z ↦ hl (.inl z)),
      ConcreteCategory.hom_ext _ _ (fun z ↦ hl (.inr z))⟩

/-- **A classical skeleton is obtained by attaching the disks of its next layer.** Suppose
$C$ is a relative CW complex with base $D$ in a Hausdorff space. Starting with $D$ as stage
zero, stage $n+1$ is a pushout of stage $n$ and one closed Euclidean $n$-disk for each given
$n$-cell. Each disk is attached by its characteristic map on the boundary sphere. The cell
coordinates are changed from the maximum norm to the Euclidean norm by a homeomorphism of pairs.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 5 and Appendix, Proposition A.2, p. 521, for the absolute
construction. Here the starting stage may be a nonempty base. -/
def attachments (n : ℕ) : AttachCells.{u} (TopCat.RelativeCWComplex.basicCell n)
    (inclusion C n.le_succ) where
  ι := cell C n
  π _ := ()
  cofan₁ := TopCat.sigmaCofan _
  cofan₂ := TopCat.sigmaCofan _
  isColimit₁ := TopCat.sigmaCofanIsColimit _
  isColimit₂ := TopCat.sigmaCofanIsColimit _
  m := familyMap C n (TopCat.diskBoundaryInclusion n)
  hm _ := rfl
  g₁ := familyDesc C n (attaching C n)
  g₂ := familyDesc C n (characteristic C n)
  isPushout := square C n

-- The labels have not been replaced by an unspecified equipotent family.
def labelEquiv (n : ℕ) : cell C n ≃ (attachments C n).ι := Equiv.refl _

@[simp] theorem attachments_cell (n : ℕ) (i : cell C n) :
    (attachments C n).cell (labelEquiv C n i) = characteristic C n i := by
  apply ConcreteCategory.hom_ext; intro z; rfl

-- The sequential diagram of the given subspaces, with their inclusions.
@[expose] def filtration : ℕ ⥤ TopCat.{u} where
  obj := stage C
  map f := inclusion C (leOfHom f)

-- The cocone of inclusions into the full classical carrier.
@[expose] def carrierCocone : Cocone (filtration C) where
  pt := TopCat.of C
  ι := { app := fun n ↦ TopCat.ofHom ⟨Set.inclusion (skeletonLT C n).subset_complex,
           continuous_inclusion _⟩ }

private theorem covers (x : C) : ∃ n : ℕ, x.val ∈ (skeletonLT C n : Set X) := by
  rw [← mem_iUnion]; simpa only [iUnion_skeletonLT_eq_complex] using x.property

/-- **The classical CW carrier is the colimit of its skeleta.** For a relative CW complex in
a Hausdorff space, the inclusions of the successive skeleta into the full carrier are a
colimit in topological spaces, even when infinitely many dimensions or cells occur.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 5 and Appendix, p. 519, for the weak topology on the union
of the skeleta. Here the initial stage is the base of a relative CW complex. -/
def carrierIsColimit : IsColimit (carrierCocone C) := by
  classical
  let val (x : C) : stage C (covers C x).choose := ⟨x.val, (covers C x).choose_spec⟩
  let g (s : Cocone (filtration C)) (x : C) : s.pt := s.ι.app (covers C x).choose (val x)
  have agree (s : Cocone (filtration C)) (n : ℕ) (x : stage C n) :
      g s ((carrierCocone C).ι.app n x) = s.ι.app n x := by
    let y := (carrierCocone C).ι.app n x
    let m := (covers C y).choose
    let k := max m n
    have eqv (j : ℕ) (hj : j ≤ k) (z : stage C j) :
        s.ι.app k (inclusion C hj z) = s.ι.app j z :=
      ConcreteCategory.congr_hom (s.w (homOfLE hj)) z
    exact (eqv m (le_max_left ..) (val y)).symm.trans (eqv n (le_max_right ..) x)
  have hc (s : Cocone (filtration C)) : Continuous (g s) := by
    apply continuous_carrier
    · let k : C(D, stage C 0) :=
        ⟨Set.inclusion (skeletonLT C 0).base_subset, continuous_inclusion _⟩
      exact ((s.ι.app 0).hom.continuous.comp k.continuous).congr (fun z ↦ (agree s 0 (k z)).symm)
    · intro n i
      let d : C(closedBall (0 : V n) 1, stage C (n + 1)) := ⟨fun z ↦ ⟨cubeMap C n i z,
        closedCell_subset_skeletonLT n i ⟨_, z.2, rfl⟩⟩, (cubeMap C n i).continuous.subtype_mk _⟩
      exact ((s.ι.app _).hom.continuous.comp d.continuous).congr (fun z ↦ (agree s _ (d z)).symm)
  exact { desc := fun s ↦ TopCat.ofHom ⟨g s, hc s⟩
          fac := fun s n ↦ ConcreteCategory.hom_ext _ _ (agree s n)
          uniq := fun s l hl ↦ ConcreteCategory.hom_ext _ _ fun x ↦
            ConcreteCategory.congr_hom (hl (covers C x).choose) (val x) }

/-- **Categorical presentation of a classical relative CW complex.** If $C$ has a classical
relative CW structure with base $D$ in a Hausdorff space, the inclusion $D\hookrightarrow C$
admits a relative cell-complex presentation in topological spaces: it is a sequential
composition of pushouts of coproducts of round disk boundary inclusions. Its stages are the
original skeleta and its cell labels are those of the given CW structure.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, Proposition A.2, p. 521, for the absolute characteristic-map
criterion. The construction here allows an arbitrary relative base. -/
@[expose] def presentation : TopCat.RelativeCWComplex (X := TopCat.of D) (Y := TopCat.of C)
    (TopCat.ofHom ⟨Set.inclusion (base_subset_complex (C := C)), continuous_inclusion _⟩) where
  F := filtration C
  isoBot := TopCat.isoOfHomeo (Homeomorph.setCongr (skeletonLT_zero_eq_base (C := C)))
  incl := (carrierCocone C).ι
  isColimit := carrierIsColimit C
  fac := rfl
  attachCells n _ := attachments C n

-- The actual cell of the categorical presentation associated to a classical label.
@[expose] def presentedCell (n : ℕ) (i : cell C n) : (presentation C).Cells :=
  ⟨n, not_isMax _, labelEquiv C n i⟩

-- Recover the given characteristic maps on all disks using the same choice of coordinates
-- in each dimension. In particular the correspondence controls maps, not just cardinalities.
theorem exists_characteristic_coordinates (n : ℕ) :
    ∃ e : (closedBall (0 : Fin n → ℝ) 1) ≃ₜ TopCat.disk.{u} n,
      (∀ i : cell C n, ∀ z, ((presentedCell C n i).ι (e z)).val = map n i z.val) ∧
      (∀ z, z.val ∈ sphere 0 1 ↔ e z ∈ range (TopCat.diskBoundaryInclusion n)) := by
  refine ⟨diskChart n, ?_, ?_⟩
  · intro i z
    change map n i ((diskChart.{u} n).symm (diskChart.{u} n z)).val = map n i z.val
    rw [Homeomorph.symm_apply_apply]
  · intro z; constructor
    · intro hz; exact ⟨sphereChart n ⟨z.val, hz⟩, rfl⟩
    · rintro ⟨a, ha⟩
      have eq : ((sphereChart.{u} n).symm a).val = z.val := by
        change ((diskChart.{u} n).symm (TopCat.diskBoundaryInclusion n a)).val = z.val
        rw [ha, Homeomorph.symm_apply_apply]
      exact eq ▸ ((sphereChart.{u} n).symm a).property

-- No labels have been lost or introduced, even for empty layers.
def cellsEquiv : (Σ n, cell C n) ≃ (presentation C).Cells where
  toFun p := presentedCell C p.1 p.2
  invFun γ := ⟨γ.j, (labelEquiv C γ.j).symm γ.k⟩
  left_inv := by rintro ⟨n, i⟩; exact congrArg (Sigma.mk n) ((labelEquiv C n).symm_apply_apply i)
  right_inv := by
    rintro ⟨n, h, k⟩
    exact congrArg (fun l ↦ { j := n, hj := h, k := l } : _ → (presentation C).Cells)
      ((labelEquiv C n).apply_symm_apply k)

@[simp] theorem cellsEquiv_apply (n : ℕ) (i : cell C n) :
    cellsEquiv C ⟨n, i⟩ = presentedCell C n i := by
  unfold cellsEquiv; rfl

end SkeletalAttachment
end Topology.RelCWComplex

namespace Topology.CWComplex

/-- **A classical CW structure gives a cellular presentation from the empty space.** For a
classical CW complex $C$ in a Hausdorff space, its underlying space is the colimit of its
given skeleta starting with the empty space. At stage $n$ the cells attached are the given
$n$-cells, presented by round disks and their boundary inclusions.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, Proposition A.2, p. 521, for the passage from characteristic-map
axioms to the skeletal construction. -/
def categoricalPresentation {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X)
    [CWComplex C] : TopCat.CWComplex (TopCat.of C) := by
  let p := RelCWComplex.SkeletalAttachment.presentation C
  exact { p with
    isoBot := p.isoBot ≪≫ TopCat.isoOfHomeo (Homeomorph.empty : (∅ : Set X) ≃ₜ PEmpty) ≪≫
      TopCat.initialIsoPEmpty.symm
    fac := initialIsInitial.hom_ext _ _ }

end Topology.CWComplex
