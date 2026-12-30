/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidEtaleNeighborhoods
import MathlibExt.AlgebraicGeometry.PerfectoidPointSections
import MathlibExt.AlgebraicGeometry.PerfectoidPointwiseSections
import MathlibExt.AlgebraicGeometry.PerfectoidRationalLocalization
import MathlibExt.AlgebraicGeometry.PerfectoidRationalSubsets
import MathlibExt.AlgebraicGeometry.PerfectoidSpaCompact
import MathlibExt.AlgebraicGeometry.PerfectoidSpaFunctions
import Mathlib.RingTheory.Unramified.Finite

/-!
# Agreement of maps to an étale space

Two maps to an étale space over the same base agree on an open set. When it is not empty, this set
is a rational subset.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidLocalModels

open CategoryTheory
open scoped Topology
open AffinePerfectoidVSite PerfectoidSiteComparison MathlibExt.RingTheory.CompleteHuberPairModels

variable {p : ℕ} [Fact p.Prime]

variable {Q P : Affine p} {g : Q ⟶ P}

namespace EtaleNbhd

/-- Two maps agree at a point. -/
private def AgreeAt {V W : Affine p} (a b : V ⟶ W) (v : Space p V) : Prop :=
  ∀ x : W.ring, v.1.relation.vle (a.hom x - b.hom x) 0

private theorem agreeAt_iff {V W M : Affine p} {m : Space p M} (hm : IsClosedPoint M m)
    (a b : V ⟶ W) (h : M ⟶ V) : AgreeAt a b (spaceMap p h m) ↔ h ≫ a = h ≫ b := by
  have key (x : W.ring) : (spaceMap p h m).1.relation.vle (a.hom x - b.hom x) 0 ↔
      h.hom (a.hom x) = h.hom (b.hom x) := by
    change m.1.relation.vle (h.hom _) (h.hom 0) ↔ _
    rw [map_zero, hm.2.1, map_sub, sub_eq_zero]
  exact ⟨fun H ↦ RingMap.ext _ _ (RingHom.ext fun x ↦ (key x).1 (H x)),
    fun H x ↦ (key x).2 congr(($H).hom x)⟩

/-- The locus where two maps from a finite unramified algebra agree is cut out by an element. -/
private theorem exists_ne_zero_iff_comp_eq {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    (f : R →+* S) (hfin : f.Finite)
    (hf : letI := f.toAlgebra; Algebra.FormallyUnramified R S) {α β : S →+* A}
    (h : α.comp f = β.comp f) : ∃ e : A, ∀ (B : Type) [CommRing B] [IsDomain B] (φ : A →+* B),
      φ e ≠ 0 ↔ φ.comp α = φ.comp β := by
  let _ := f.toAlgebra
  let _ := (α.comp f).toAlgebra
  have : Module.Finite R S := hfin
  have : Algebra.FormallyUnramified R S := hf
  let α' : S →ₐ[R] A := ⟨α, fun _ ↦ rfl⟩
  let β' : S →ₐ[R] A := ⟨β, fun x ↦ congr($h x).symm⟩
  refine ⟨Algebra.FormallyUnramified.equalizerIdempotent α' β', fun B _ _ φ ↦ ?_⟩
  let _ := (φ.comp (α.comp f)).toAlgebra
  let φ' : A →ₐ[R] B := ⟨φ, fun _ ↦ rfl⟩
  have h1 : φ (Algebra.FormallyUnramified.equalizerIdempotent α' β') =
      Algebra.FormallyUnramified.equalizerIdempotent (φ'.comp α') (φ'.comp β') :=
    Algebra.FormallyUnramified.map_equalizerIdempotent α' β' φ'
  have h2 := IsIdempotentElem.iff_eq_zero_or_one.1
    (Algebra.FormallyUnramified.isIdempotentElem_equalizerIdempotent (φ'.comp α') (φ'.comp β'))
  rw [h1]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have := Algebra.FormallyUnramified.equalizerIdempotent_eq_one_iff.1 (h2.resolve_left h0)
    exact RingHom.ext fun x ↦ congr($this x)
  · have h3 : φ'.comp α' = φ'.comp β' := AlgHom.ext fun x ↦ congr($h0 x)
    rw [h3, Algebra.FormallyUnramified.equalizerIdempotent_self]
    exact one_ne_zero

/-- Two maps to an étale space over the same base agree on an open set: the diagonal of a finite
étale algebra is cut out by an idempotent. -/
private theorem isOpen_agreeAt {V W P : Affine p} {w : W ⟶ P} (hw : IsEtale p w) (a b : V ⟶ W)
    (hab : a ≫ w = b ≫ w) : IsOpen {v | AgreeAt a b v} := by
  refine isOpen_iff_forall_mem_open.2 fun v₀ hv₀ ↦ ?_
  obtain ⟨M₀, h₀, m₀, hm₀, rfl, -⟩ := exists_geometricPoint V v₀
  have hab₀ : h₀ ≫ a = h₀ ≫ b := (agreeAt_iff hm₀ a b h₀).1 hv₀
  obtain ⟨C⟩ := hw (spaceMap p a (spaceMap p h₀ m₀))
  have hbC : spaceMap p b (spaceMap p h₀ m₀) ∈ Set.range C.source.map.spa := by
    have : spaceMap p b (spaceMap p h₀ m₀) = spaceMap p a (spaceMap p h₀ m₀) :=
      congrArg (fun k : M₀ ⟶ W ↦ spaceMap p k m₀) hab₀.symm
    rw [this]
    exact C.point
  obtain ⟨A, hA⟩ := C.source.preimage a ⟨_, C.point⟩
  obtain ⟨B, hB⟩ := C.source.preimage b ⟨_, hbC⟩
  obtain ⟨D, hD⟩ := A.inter B ⟨spaceMap p h₀ m₀, hA ▸ C.point, hB ▸ hbC⟩
  rw [hA, hB] at hD
  let ι : D.affine ⟶ V := D.map
  obtain ⟨a₁, ha₁, -⟩ := existsUnique_rational_factor C.source (ι ≫ a) fun u ↦
    (hD.le ⟨u, rfl⟩).1
  obtain ⟨b₁, hb₁, -⟩ := existsUnique_rational_factor C.source (ι ≫ b) fun u ↦
    (hD.le ⟨u, rfl⟩).2
  let f : C.cover ⟶ C.target.affine := C.coverMap
  let j : C.source.affine ⟶ C.cover := C.identification.hom ≫ C.opening.map
  have sq : (C.source.map : C.source.affine ⟶ W) ≫ w = (j ≫ f) ≫ C.target.map :=
    RingMap.ext _ _ C.square
  have hf : (a₁ ≫ j) ≫ f = (b₁ ≫ j) ≫ f := by
    refine RationalModel.hom_ext C.target ?_
    have h (x : D.affine ⟶ C.source.affine) : ((x ≫ j) ≫ f) ≫ C.target.map =
        (x ≫ C.source.map) ≫ w := by
      rw [Category.assoc, Category.assoc, ← Category.assoc j, ← sq, Category.assoc]
    rw [h, h, ha₁, hb₁, Category.assoc, Category.assoc, hab]
  -- Maps to the source of the chart are determined both in `W` and in the cover.
  have hj {M : Affine p} (x : M ⟶ D.affine) : x ≫ a₁ ≫ j = x ≫ b₁ ≫ j ↔
      (x ≫ ι) ≫ a = (x ≫ ι) ≫ b := by
    rw [Category.assoc x ι, Category.assoc x ι, ← ha₁, ← hb₁]
    constructor
    · intro h
      have : x ≫ a₁ = x ≫ b₁ := by
        refine (cancel_mono C.identification.hom).1 (RationalModel.hom_ext C.opening ?_)
        simpa only [j, Category.assoc] using h
      rw [← Category.assoc, this, Category.assoc]
    · intro h
      have : x ≫ a₁ = x ≫ b₁ :=
        RationalModel.hom_ext C.source (by simpa only [Category.assoc] using h)
      rw [← Category.assoc, this, Category.assoc]
  have hu : letI := f.hom.toAlgebra
      Algebra.FormallyUnramified C.target.affine.ring C.cover.ring := by
    let _ := f.hom.toAlgebra
    have : Algebra.Etale C.target.affine.ring C.cover.ring := C.finite_etale.2.1
    infer_instance
  obtain ⟨e, he⟩ := exists_ne_zero_iff_comp_eq f.hom C.finite_etale.1 hu
    (α := (a₁ ≫ j).hom) (β := (b₁ ≫ j).hom)
    (congrArg (fun k : D.affine ⟶ C.target.affine ↦ k.hom) hf)
  -- The element `e` does not vanish at a point exactly when the maps agree there.
  have key {M : Affine p} {m : Space p M} (hm : IsClosedPoint M m) (x : M ⟶ D.affine) :
      ¬ (spaceMap p x m).1.relation.vle e 0 ↔ AgreeAt a b (D.map.spa (spaceMap p x m)) := by
    have : IsDomain M.ring := hm.1.isDomain
    have h1 : ¬ (spaceMap p x m).1.relation.vle e 0 ↔ x.hom e ≠ 0 := by
      change ¬ m.1.relation.vle (x.hom e) (x.hom 0) ↔ _
      rw [map_zero, hm.2.1]
    rw [h1, he]
    refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ ((hj x).trans (agreeAt_iff hm a b (x ≫ ι)).symm)
    · exact RingMap.ext _ _ h
    · exact congrArg (fun k : M ⟶ C.cover ↦ k.hom) h
  refine ⟨D.map.spa '' {u | ¬ u.1.relation.vle e 0}, ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨M, x, m, hm, rfl, -⟩ := exists_geometricPoint D.affine u
    exact (key hm x).1 hu
  · refine D.embedding.isOpenMap _ ?_
    have h : {u : Space p D.affine | ¬ u.1.relation.vle e 0} =
        Subtype.val ⁻¹' AffineAdicSpectra.basicOpen 0 e := by
      ext u
      let _ := u.1.relation
      exact ⟨fun h ↦ ⟨ValuativeRel.zero_vle _, h⟩, And.right⟩
    have ho : IsOpen (AffineAdicSpectra.basicOpen 0 e) :=
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, _, rfl⟩
    rw [h]
    exact ho.preimage continuous_subtype_val
  · obtain ⟨k, hk, -⟩ := factor_at_closed hm₀ D h₀ (hD.ge ⟨C.point, hbC⟩)
    refine ⟨spaceMap p k m₀, ?_, congrArg (fun x : M₀ ⟶ V ↦ spaceMap p x m₀) hk⟩
    refine (key hm₀ k).2 ?_
    have : D.map.spa (spaceMap p k m₀) = spaceMap p h₀ m₀ :=
      congrArg (fun x : M₀ ⟶ V ↦ spaceMap p x m₀) hk
    rw [this]
    exact hv₀

/-- A nonempty open agreement locus is rational, since the space of points is compact. -/
private theorem exists_rationalModel_agreeAt {V W : Affine p} (a b : V ⟶ W)
    (ho : IsOpen {v | AgreeAt a b v}) (hne : {v | AgreeAt a b v}.Nonempty) :
    ∃ D : RationalModel p V, Set.range D.map.spa = {v | AgreeAt a b v} := by
  classical
  let t : V.ring := V.parameter
  let d (x : W.ring) : V.ring := a.hom x - b.hom x
  have hn0 (v : Space p V) (n : ℕ) : ¬ v.1.relation.vle (t ^ n) 0 :=
    (V.toHuberPair.isUnit_iff _).1 (V.parameter.isUnit.pow n) v
  have hopen (i : W.ring × ℕ) : IsOpen {v : Space p V | v.1.relation.vle (t ^ i.2) (d i.1)} := by
    have h : {v : Space p V | v.1.relation.vle (t ^ i.2) (d i.1)} =
        Subtype.val ⁻¹' AffineAdicSpectra.basicOpen (t ^ i.2) (d i.1) := by
      ext v
      let _ := v.1.relation
      exact ⟨fun h ↦ ⟨h, fun h' ↦ hn0 v _ ((h : v.1.relation.vle _ _).trans h')⟩, And.left⟩
    have ho : IsOpen (AffineAdicSpectra.basicOpen (t ^ i.2) (d i.1)) :=
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, _, rfl⟩
    rw [h]
    exact ho.preimage continuous_subtype_val
  have hcov : {v : Space p V | AgreeAt a b v}ᶜ ⊆
      ⋃ i : W.ring × ℕ, {v : Space p V | v.1.relation.vle (t ^ i.2) (d i.1)} := by
    intro v hv
    obtain ⟨x, hx⟩ := not_forall.1 hv
    obtain ⟨n, hn⟩ := V.parameter_nilpotent.exists_pow_mem_of_mem_nhds
      ((v.2.1 (d x)).mem_nhds hx)
    exact Set.mem_iUnion.2 ⟨(x, n), (v.1.relation.vle_total _ _).resolve_right hn⟩
  obtain ⟨F, hF⟩ := (V.toHuberPair.isCompact_space.of_isClosed_subset ho.isClosed_compl
    (Set.subset_univ _)).elim_finite_subcover _ hopen hcov
  let N := F.sup Prod.snd + 1
  have hset : rationalSet p V (insert (t ^ N) (F.image fun i ↦ d i.1)) (t ^ N) =
      {v | AgreeAt a b v} := by
    ext v
    let _ := v.1.relation
    refine ⟨fun hv ↦ by_contra fun hv' ↦ ?_, fun hv ↦ ⟨hn0 v N, fun y hy ↦ ?_⟩⟩
    · obtain ⟨i, hi, hi'⟩ := Set.mem_iUnion₂.1 (hF hv')
      have h1 := (hi' : v.1.relation.vle (t ^ i.2) (d i.1)).trans
        (hv.2 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)))
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Finset.le_sup hi : i.2 ≤ F.sup Prod.snd)
      have h2 : v.1.relation.vle (1 * t ^ i.2) (t ^ m * t * t ^ i.2) := by
        rw [one_mul, show t ^ m * t * t ^ i.2 = t ^ N by simp only [N, hm]; ring]
        exact h1
      have h3 := v.1.relation.vle_mul_cancel (hn0 v _) h2
      have h4 : v.1.relation.vle t 1 :=
        (v.1.relation.vle_total _ _).resolve_right (V.toHuberPair.parameter_vlt_one v)
      have h5 : v.1.relation.vle (t ^ m) 1 := by simpa using ValuativeRel.pow_vle_pow h4 m
      refine V.toHuberPair.parameter_vlt_one v (h3.trans ?_)
      simpa using v.1.relation.mul_vle_mul_left h5 t
    · obtain rfl | hy := Finset.mem_insert.1 hy
      · exact (v.1.relation.vle_total _ _).elim id id
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
        exact (hv i.1 : v.1.relation.vle _ _).trans (ValuativeRel.zero_vle _)
  obtain ⟨D, h1, h2⟩ := exists_rationalModel V (insert (t ^ N) (F.image fun i ↦ d i.1)) (t ^ N)
    (by
      rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Finset.mem_coe.2
        (Finset.mem_insert_self _ _))) (V.parameter.isUnit.pow N)]
      exact isOpen_univ) (hset ▸ hne)
  exact ⟨D, by rw [D.range, h1, h2, hset]⟩

/-- Two maps of étale neighbourhoods agree on a refinement. -/
theorem exists_equalizer {V W : EtaleNbhd g} (a b : V ⟶ W) :
    ∃ (U : EtaleNbhd g) (c : U ⟶ V), c ≫ a = c ≫ b := by
  have hQ (x : Space p Q) : AgreeAt a.hom b.hom (spaceMap p V.point x) := fun y ↦ by
    have h (c : V ⟶ W) : V.point.hom (c.hom.hom y) = W.point.hom y :=
      congrArg (fun k : Q ⟶ W.space ↦ k.hom y) c.point
    change x.1.relation.vle (V.point.hom _) (V.point.hom 0)
    rw [map_sub, h, h, sub_self, map_zero]
    exact (x.1.relation.vle_total 0 0).elim id id
  obtain ⟨x⟩ := nonempty_space Q
  obtain ⟨D, hD⟩ := exists_rationalModel_agreeAt a.hom b.hom
    (isOpen_agreeAt W.etale a.hom b.hom (a.base.trans b.base.symm)) ⟨_, hQ x⟩
  obtain ⟨k, hk, -⟩ :=
    PerfectoidSiteComparison.existsUnique_rational_factor D V.point fun v ↦ hD ▸ hQ v
  refine ⟨⟨D.affine, (D.map : D.affine ⟶ V.space) ≫ V.toBase, k, V.etale.rational D, ?_⟩,
    ⟨D.map, rfl, hk⟩, EtaleNbhd.Hom.ext (hom_ext_of_points _ _ fun M m hm u ↦ ?_)⟩
  · rw [← Category.assoc, hk, V.fac]
  · have h : AgreeAt a.hom b.hom (spaceMap p (u ≫ (D.map : D.affine ⟶ V.space)) m) :=
      hD.le ⟨spaceMap p u m, rfl⟩
    exact (Category.assoc _ _ _).symm.trans (((agreeAt_iff hm _ _ _).1 h).trans
      (Category.assoc _ _ _))

end EtaleNbhd

end MathlibExt.AlgebraicGeometry.PerfectoidLocalModels
