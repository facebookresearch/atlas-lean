/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidLocalModels
import MathlibExt.AlgebraicGeometry.PerfectoidClopenParts
import MathlibExt.AlgebraicGeometry.PerfectoidPointSections
import MathlibExt.AlgebraicGeometry.PerfectoidRationalLocalization
import MathlibExt.AlgebraicGeometry.PerfectoidRationalSubsets
import MathlibExt.AlgebraicGeometry.PerfectoidSpaFunctions

/-!
# Étale neighbourhoods of a map of affine perfectoids

The étale neighbourhoods of a map `Q ⟶ P` are the étale maps to `P` through which it factors. A
function on a neighbourhood that is a unit on `Q`, or lies in the plus ring of `Q`, has the same
property on a refinement, and every idempotent of `Q` is the image of a function on a neighbourhood.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidLocalModels

open CategoryTheory
open scoped Topology
open AffinePerfectoidVSite MathlibExt.RingTheory.CompleteHuberPairModels

variable {p : ℕ} [Fact p.Prime]

/-- An étale map to `P` with a factorization of `g : Q ⟶ P`. -/
structure EtaleNbhd {Q P : Affine p} (g : Q ⟶ P) where
  /-- The étale space over `P`. -/
  space : Affine p
  /-- The étale map to `P`. -/
  toBase : space ⟶ P
  /-- The map from `Q`. -/
  point : Q ⟶ space
  etale : IsEtale p toBase
  fac : point ≫ toBase = g

variable {Q P : Affine p} {g : Q ⟶ P}

/-- A map of étale neighbourhoods is a map over `P` that is compatible with the maps from `Q`. -/
@[ext] structure EtaleNbhd.Hom (V W : EtaleNbhd g) where
  /-- The underlying map. -/
  hom : V.space ⟶ W.space
  base : hom ≫ W.toBase = V.toBase
  point : V.point ≫ hom = W.point

/-- Étale neighbourhoods of `g` and their maps form a category. -/
instance EtaleNbhd.instCategory : Category (EtaleNbhd g) where
  Hom := EtaleNbhd.Hom
  id V := ⟨𝟙 _, Category.id_comp _, Category.comp_id _⟩
  comp a b := ⟨a.hom ≫ b.hom, by rw [Category.assoc, b.base, a.base],
    by rw [← Category.assoc, a.point, b.point]⟩
  id_comp _ := EtaleNbhd.Hom.ext (Category.id_comp _)
  comp_id _ := EtaleNbhd.Hom.ext (Category.comp_id _)
  assoc _ _ _ := EtaleNbhd.Hom.ext (Category.assoc _ _ _)

open PerfectoidSiteComparison

/-- Two maps to a rational subset agree if they agree in the ambient space. -/
theorem RationalModel.hom_ext (D : RationalModel p P) {a b : Q ⟶ D.affine}
    (h : a ≫ D.map = b ≫ D.map) : a = b :=
  (existsUnique_rational_factor D (a ≫ D.map) (fun v ↦ ⟨spaceMap p a v, rfl⟩)).unique rfl h.symm

-- Restrict the two isomorphic sides of a chart to the same rational subset.
private lemma restrict_chart {V C : Affine p} (D U : RationalModel p V)
    (W : RationalModel p C) (i : U.affine ≅ W.affine) (x : Space p D.affine)
    (hx : D.map.spa x ∈ Set.range U.map.spa) :
    ∃ (N : RationalModel p D.affine) (O : RationalModel p C) (j : N.affine ≅ O.affine)
      (a : N.affine ⟶ U.affine), x ∈ Set.range N.map.spa ∧
      (N.map : N.affine ⟶ D.affine) ≫ D.map = a ≫ U.map ∧
      j.hom ≫ O.map = a ≫ i.hom ≫ W.map := by
  obtain ⟨N, hN⟩ := U.preimage (show D.affine ⟶ V from D.map) ⟨x, hx⟩
  have hnx : x ∈ Set.range N.map.spa := by rw [hN]; exact hx
  obtain ⟨a, ha, _⟩ := existsUnique_rational_factor U ((N.map : N.affine ⟶ D.affine) ≫ D.map)
    (fun v ↦ (show N.map.spa v ∈ spaceMap p D.map ⁻¹' Set.range U.map.spa by
      rw [← hN]; exact Set.mem_range_self v))
  let f : W.affine ⟶ V := i.inv ≫ U.map
  let b := a ≫ i.hom
  have hb : b ≫ f = (N.map : N.affine ⟶ D.affine) ≫ D.map := by
    simp only [b, f, Category.assoc, Iso.hom_inv_id_assoc, ha]
  have hv (v : Space p N.affine) : spaceMap p b v ∈ spaceMap p f ⁻¹' Set.range D.map.spa := by
    change spaceMap p (b ≫ f) v ∈ Set.range D.map.spa
    rw [hb]
    exact ⟨N.map.spa v, rfl⟩
  obtain ⟨v, _⟩ := id hnx
  obtain ⟨J, hJ⟩ := D.preimage f ⟨_, hv v⟩
  obtain ⟨O, hO⟩ := W.trans J
  rw [hJ] at hO
  obtain ⟨j, hj, _⟩ := existsUnique_rational_factor O (b ≫ W.map) (fun t ↦ by
    rw [hO]; exact ⟨_, hv t, rfl⟩)
  have hO' (t : Space p O.affine) : O.map.spa t ∈ W.map.spa ''
      (spaceMap p f ⁻¹' Set.range D.map.spa) := by rw [← hO]; exact Set.mem_range_self t
  obtain ⟨k, hk, _⟩ := existsUnique_rational_factor W (show O.affine ⟶ C from O.map)
    (fun t ↦ Set.image_subset_range _ _ (hO' t))
  have hjk : j ≫ k = b := RationalModel.hom_ext W (by rw [Category.assoc, hk, hj])
  obtain ⟨q, hq, _⟩ := existsUnique_rational_factor D (k ≫ f) (fun t ↦ by
    obtain ⟨z, hz, he⟩ := hO' t
    have he' : spaceMap p k t = z := W.embedding.injective (by
      change spaceMap p (k ≫ W.map) t = _
      rw [hk]; exact he.symm)
    exact (show spaceMap p k t ∈ spaceMap p f ⁻¹' Set.range D.map.spa by rw [he']; exact hz))
  obtain ⟨r, hr, _⟩ := existsUnique_rational_factor N q (fun t ↦ by
    rw [hN]
    change spaceMap p (q ≫ D.map) t ∈ Set.range U.map.spa
    rw [hq]
    exact ⟨spaceMap p (k ≫ i.inv) t, rfl⟩)
  have hjr : j ≫ r = 𝟙 _ := by
    apply RationalModel.hom_ext N
    apply RationalModel.hom_ext D
    rw [Category.assoc j r, hr, Category.assoc, hq, ← Category.assoc, hjk, hb, Category.id_comp]
  have hrb : r ≫ b = k := by
    apply (cancel_mono i.inv).mp
    apply RationalModel.hom_ext U
    change (r ≫ b) ≫ i.inv ≫ U.map = k ≫ i.inv ≫ U.map
    change (r ≫ b) ≫ f = k ≫ f
    rw [Category.assoc, hb, ← Category.assoc, hr, hq]
  have hrj : r ≫ j = 𝟙 _ := by
    apply RationalModel.hom_ext O
    rw [Category.assoc, hj, ← Category.assoc, hrb, hk, Category.id_comp]
  exact ⟨N, O, ⟨j, r, hjr, hrj⟩, a, hnx, ha.symm, by rw [hj]; exact Category.assoc _ _ _⟩

/-- A rational subset of an étale space over `P` is étale over `P`. -/
theorem IsEtale.rational {V : Affine p} {b : V ⟶ P} (hb : IsEtale p b) (D : RationalModel p V) :
    IsEtale p (show D.affine ⟶ P from (D.map : D.affine ⟶ V) ≫ b) := by
  intro x
  obtain ⟨C⟩ := hb (D.map.spa x)
  obtain ⟨N, O, j, a, hx, hN, hO⟩ :=
    restrict_chart D C.source C.opening C.identification x C.point
  refine ⟨⟨N, hx, C.target, C.cover, C.coverMap, C.finite_etale, O, j, ?_⟩⟩
  let f : C.cover ⟶ C.target.affine := C.coverMap
  have sq : (C.source.map : C.source.affine ⟶ V) ≫ b =
      C.identification.hom ≫ C.opening.map ≫ f ≫ C.target.map := RingMap.ext _ _ C.square
  have e : (N.map : N.affine ⟶ D.affine) ≫ D.map ≫ b = j.hom ≫ O.map ≫ f ≫ C.target.map := by
    rw [← Category.assoc, hN, Category.assoc, sq, ← Category.assoc j.hom, hO]
    simp only [Category.assoc]
  exact congrArg (fun q : N.affine ⟶ P ↦ q.hom) e

private theorem exists_rationalModel_of_mem (g : Q ⟶ P) (T : Finset P.ring) (s : P.ring)
    (hT : Ideal.span (T : Set P.ring) = ⊤)
    (h : ∀ v : Space p Q, spaceMap p g v ∈ rationalSet p P T s) :
    ∃ (D : RationalModel p P) (k : Q ⟶ D.affine), k ≫ D.map = g ∧
      FractionCondition p T s D.affine.toHuberPair D.map := by
  obtain ⟨v⟩ := nonempty_space Q
  obtain ⟨D, rfl, rfl⟩ := exists_rationalModel P T s (by rw [hT]; exact isOpen_univ) ⟨_, h v⟩
  obtain ⟨k, hk, -⟩ := existsUnique_rational_factor D g fun v ↦ D.range ▸ h v
  exact ⟨D, k, hk, D.fractions⟩

/-- If `g` makes `a` invertible, it factors through a rational subset where `a` is invertible. -/
theorem exists_rationalModel_isUnit (g : Q ⟶ P) (a : P.ring) (h : IsUnit (g.hom a)) :
    ∃ (D : RationalModel p P) (k : Q ⟶ D.affine), k ≫ D.map = g ∧ IsUnit (D.map.hom a) := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨t, ht⟩ := exists_unit_hom_vle g b
  obtain ⟨D, k, hk, u, hu, -⟩ := exists_rationalModel_of_mem g {(t : P.ring)} a
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) t.isUnit) fun v ↦ by
      refine ⟨?_, fun x hx ↦ ?_⟩
      · change ¬v.1.relation.vle (g.hom a) (g.hom 0)
        rw [map_zero, ← hb]
        exact (HuberPair.isUnit_iff _ _).1 b.isUnit v
      · rw [Finset.mem_singleton.1 hx]
        change v.1.relation.vle (g.hom t) (g.hom a)
        exact hb ▸ ht v
  exact ⟨D, k, hk, u, hu⟩

namespace EtaleNbhd

/-- A ring map lifting `g` along a finite étale map is a map of affine perfectoids. -/
theorem lift_finite {A X : Affine p} {f : A ⟶ P} (hf : IsFiniteEtale f) (g : X ⟶ P)
    (φ : A.ring →+* X.ring) (hφ : φ.comp f.hom = g.hom) :
    ∃ a : X ⟶ A, a.hom = φ := by
  let i := (g.hom.comp P.plus.subtype).codRestrict X.plus (fun x ↦ g.plus _ x.property)
  let : Algebra P.plus A.ring := (f.hom.comp P.plus.subtype).toAlgebra
  have hp (x : A.ring) (hx : x ∈ A.plus) : φ x ∈ X.plus := by
    apply Subring.isIntegrallyClosedIn_iff.mp X.plus_integral
    refine IsIntegral.map_of_comp_eq (R := P.plus) i φ ?_ ((hf.2.2 x).mp hx)
    ext y
    exact (DFunLike.congr_fun hφ y.val).symm
  refine ⟨⟨φ, HuberPair.continuous_of_map_plus φ hp (Units.map f.hom.toMonoidHom P.parameter) ?_,
    hp⟩, rfl⟩
  change IsTopologicallyNilpotent (φ.comp f.hom P.parameter)
  rw [hφ]
  exact P.parameter_nilpotent.map g.continuous

private def restrict (V : EtaleNbhd g) (D : RationalModel p V.space) {k : Q ⟶ D.affine}
    (hk : k ≫ D.map = V.point) : EtaleNbhd g :=
  ⟨D.affine, (D.map : D.affine ⟶ V.space) ≫ V.toBase, k, V.etale.rational D,
    by rw [← Category.assoc, hk, V.fac]⟩

/-- A function whose image lies in the plus ring of `Q` lies in the plus ring of a refinement. -/
theorem exists_plus (V : EtaleNbhd g) (a : V.space.ring) (h : V.point.hom a ∈ Q.plus) :
    ∃ (U : EtaleNbhd g) (c : U ⟶ V), c.hom.hom a ∈ U.space.plus := by
  classical
  obtain ⟨D, k, hk, u, hu, hf⟩ := exists_rationalModel_of_mem V.point {a, 1} 1
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one) fun v ↦ by
      refine ⟨?_, fun t ht ↦ ?_⟩
      · change ¬v.1.relation.vle (V.point.hom 1) (V.point.hom 0)
        rw [map_one, map_zero]
        exact v.1.relation.not_vle_one_zero
      · change v.1.relation.vle (V.point.hom t) (V.point.hom 1)
        rw [map_one]
        obtain rfl | rfl := by simpa using ht
        · exact v.2.2 _ h
        · rw [map_one]
          exact (v.1.relation.vle_total 1 1).elim id id
  have h₁ : u = 1 := Units.ext (hu.trans (map_one _))
  have ha := hf a (by simp)
  rw [h₁, inv_one, Units.val_one, mul_one] at ha
  exact ⟨V.restrict D hk, ⟨D.map, rfl, hk⟩, ha⟩

/-- A function that is invertible on `Q` is invertible on a refinement. -/
theorem exists_isUnit (V : EtaleNbhd g) (a : V.space.ring) (h : IsUnit (V.point.hom a)) :
    ∃ (U : EtaleNbhd g) (c : U ⟶ V), IsUnit (c.hom.hom a) := by
  obtain ⟨D, k, hk, ha⟩ := exists_rationalModel_isUnit V.point a h
  exact ⟨V.restrict D hk, ⟨D.map, rfl, hk⟩, ha⟩

/-- Every idempotent of `Q` is the image of a function on an étale neighbourhood. -/
theorem exists_idempotent (e : Q.ring) (he : e * e = e) :
    ∃ (V : EtaleNbhd g) (a : V.space.ring), V.point.hom a = e := by
  let k : P.ring →ₙ+* Q.ring :=
    { toFun x := e * g.hom x
      map_mul' x y := by rw [map_mul, mul_mul_mul_comm, he]
      map_zero' := by rw [map_zero, mul_zero]
      map_add' x y := by rw [map_add, mul_add] }
  have hk : k 1 = e := by
    change e * g.hom 1 = e
    rw [map_one, mul_one]
  obtain ⟨f, hf⟩ := disjointUnion.exists_hom he k (continuous_const.mul g.continuous) hk
    (fun a ha ↦ Q.plus.mul_mem (Q.mem_plus_of_mul_self he) (g.plus a ha)) g
  refine ⟨⟨disjointUnion P P, disjointUnion.desc (𝟙 P) (𝟙 P), f, (isEtale_id P).desc
    (isEtale_id P), RingMap.ext _ _ (RingHom.ext fun x ↦ ?_)⟩, disjointUnion.idem P P, ?_⟩
  · refine (hf (x, x)).trans ?_
    change e * g.hom x + (1 - e) * g.hom x = g.hom x
    ring
  · refine (hf (1, 0)).trans ?_
    rw [hk, map_zero, mul_zero, add_zero]

end EtaleNbhd

end MathlibExt.AlgebraicGeometry.PerfectoidLocalModels
