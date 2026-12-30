/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.FilteredColimit
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Henselian
public import Mathlib.FieldTheory.IsSepClosed
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Étale neighbourhoods of a field-valued point

Let `R` be a commutative ring and `R → Ω` a map to a field. The étale `R`-algebras `E` with an
`R`-algebra map `E → Ω` form a filtered category, and their colimit is a henselian local ring whose
residue field embeds in `Ω`. If `Ω` is separably closed, it is strictly henselian.
-/

@[expose] public section

universe u

open CategoryTheory Limits TensorProduct

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

variable (R : Type u) [CommRing R] (Ω : Type u) [Field Ω] [Algebra R Ω]

variable {R Ω} in
-- Two maps of étale algebras that agree at a point are equalized by an étale algebra through which
-- the point factors.
theorem exists_coequalizer {A A' : Type u} [CommRing A] [CommRing A'] [Algebra R A] [Algebra R A']
    [Algebra.Etale R A] [Algebra.Etale R A'] (a b : A →ₐ[R] A') (ψ : A' →ₐ[R] Ω)
    (h : ψ.comp a = ψ.comp b) : ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B)
      (_ : Algebra.Etale R B) (i : A' →ₐ[R] B) (φ : B →ₐ[R] Ω), i.comp a = i.comp b ∧
        φ.comp i = ψ := by
  let m : A ⊗[R] A →ₐ[R] A := Algebra.TensorProduct.lmul' R
  let c : A ⊗[R] A →ₐ[R] A' := Algebra.TensorProduct.lift a b fun _ _ ↦ Commute.all _ _
  let _ : Algebra (A ⊗[R] A) A := m.toAlgebra
  let _ : Algebra (A ⊗[R] A) A' := c.toAlgebra
  have : IsScalarTower R (A ⊗[R] A) A :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (m.commutes r).symm
  have : IsScalarTower R (A ⊗[R] A) A' :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (c.commutes r).symm
  have : Algebra.Etale R (A ⊗[R] A) := .comp R A _
  have : Algebra.Etale (A ⊗[R] A) A := .of_restrictScalars R _ _
  have : Algebra.Etale R (A' ⊗[A ⊗[R] A] A) := .comp R A' _
  have hpt : ∀ z : A ⊗[R] A, ψ (c z) = ψ (a (m z)) := by
    intro z
    induction z with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, hx, hy]
    | tmul x y =>
      simp only [c, m, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
        map_mul]
      congr 1
      exact (DFunLike.congr_fun h y).symm
  let _ : Algebra (A ⊗[R] A) Ω := (ψ.comp c).toAlgebra
  have : IsScalarTower R (A ⊗[R] A) Ω :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((ψ.comp c).commutes r).symm
  let f₁ : A' →ₐ[A ⊗[R] A] Ω := { toRingHom := ψ.toRingHom, commutes' := fun z ↦ rfl }
  let f₂ : A →ₐ[A ⊗[R] A] Ω :=
    { toRingHom := (ψ.comp a).toRingHom, commutes' := fun z ↦ (hpt z).symm }
  refine ⟨A' ⊗[A ⊗[R] A] A, inferInstance, inferInstance, inferInstance,
    (Algebra.TensorProduct.includeLeft : A' →ₐ[A ⊗[R] A] _).restrictScalars R,
    (Algebra.TensorProduct.lift f₁ f₂ fun _ _ ↦ Commute.all _ _).restrictScalars R, ?_, ?_⟩
  · refine AlgHom.ext fun x ↦ ?_
    have h1 : ∀ z : A ⊗[R] A, (c z) ⊗ₜ[A ⊗[R] A] (1 : A) = (1 : A') ⊗ₜ[A ⊗[R] A] m z := fun z ↦ by
      have h2 : c z = z • (1 : A') := by rw [Algebra.smul_def, mul_one]; rfl
      have h3 : m z = z • (1 : A) := by rw [Algebra.smul_def, mul_one]; rfl
      rw [h2, h3, smul_tmul]
    have h2 := h1 (x ⊗ₜ 1)
    have h3 := h1 (1 ⊗ₜ x)
    simp only [c, m, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
      map_one, mul_one, one_mul] at h2 h3
    exact h2.trans h3.symm
  · refine AlgHom.ext fun x ↦ ?_
    change (Algebra.TensorProduct.lift f₁ f₂ fun _ _ ↦ Commute.all _ _) (x ⊗ₜ 1) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl

variable {R Ω} in
-- A simple root in `Ω` of a monic polynomial over an étale algebra with a point is the value of a
-- root in an étale algebra over it.
theorem exists_etale_root {A : Type u} [CommRing A] [Algebra R A] [Algebra.Etale R A]
    (ψ : A →ₐ[R] Ω) (F : Polynomial A) (hF : F.Monic) (α : Ω) (h0 : F.eval₂ ψ.toRingHom α = 0)
    (h1 : F.derivative.eval₂ ψ.toRingHom α ≠ 0) : ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B)
      (_ : Algebra.Etale R B) (i : A →ₐ[R] B) (φ : B →ₐ[R] Ω) (x : B), φ.comp i = ψ ∧ φ x = α ∧
        F.eval₂ i.toRingHom x = 0 := by
  let Q : StandardEtalePair A := ⟨F, hF, F.derivative, 1, 0, 1, by simp⟩
  let _ : Algebra A Ω := ψ.toRingHom.toAlgebra
  have hmap : Q.HasMap α := ⟨h0, isUnit_iff_ne_zero.2 h1⟩
  let _ : Algebra R Q.Ring := ((algebraMap A Q.Ring).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A Q.Ring := IsScalarTower.of_algebraMap_eq fun r ↦ rfl
  refine ⟨Q.Ring, inferInstance, inferInstance, .comp R A _, IsScalarTower.toAlgHom R _ _,
    { toRingHom := (Q.lift α hmap).toRingHom
      commutes' := fun r ↦ ?_ }, Q.X, ?_, Q.lift_X α hmap, Q.hasMap_X.1⟩
  · exact ((Q.lift α hmap).commutes (algebraMap R A r)).trans (ψ.commutes r)
  · exact AlgHom.ext fun x ↦ (Q.lift α hmap).commutes x

variable {R Ω} in
-- An element not vanishing at the point of an étale algebra is a unit in an étale algebra over it.
theorem exists_etale_isUnit {A : Type u} [CommRing A] [Algebra R A] [Algebra.Etale R A]
    (ψ : A →ₐ[R] Ω) (a : A) (ha : ψ a ≠ 0) : ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B)
      (_ : Algebra.Etale R B) (i : A →ₐ[R] B) (φ : B →ₐ[R] Ω), φ.comp i = ψ ∧ IsUnit (i a) := by
  have : Algebra.Etale A (Localization.Away a) := .of_isLocalizationAway a
  have h1 : ∀ y : Submonoid.powers a, IsUnit (ψ y) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact (isUnit_iff_ne_zero.2 ha).pow n
  refine ⟨Localization.Away a, inferInstance, inferInstance, .comp R A _,
    IsScalarTower.toAlgHom R _ _, IsLocalization.liftAlgHom (M := Submonoid.powers a) h1, ?_,
    IsLocalization.Away.algebraMap_isUnit a⟩
  exact AlgHom.ext fun x ↦ IsLocalization.lift_eq _ x

-- A small model of the étale `R`-algebras with a point in `Ω`: quotients of polynomial rings in
-- finitely many variables.
structure EtaleNbhd : Type u where
  -- The number of variables.
  n : ℕ
  -- The ideal of relations.
  I : Ideal (MvPolynomial (Fin n) R)
  -- The quotient is étale.
  etale : Algebra.Etale R (MvPolynomial (Fin n) R ⧸ I)
  -- The point.
  point : (MvPolynomial (Fin n) R ⧸ I) →ₐ[R] Ω

namespace EtaleNbhd

variable {R Ω}

-- The algebra of an étale neighbourhood.
abbrev ring (E : EtaleNbhd R Ω) : Type u := MvPolynomial (Fin E.n) R ⧸ E.I

instance instEtaleRing (E : EtaleNbhd R Ω) : Algebra.Etale R E.ring := E.etale

-- Every étale algebra with a point is isomorphic to one of the small model.
theorem exists_equiv (B : Type u) [CommRing B] [Algebra R B] [Algebra.Etale R B] (φ : B →ₐ[R] Ω) :
    ∃ (E : EtaleNbhd R Ω) (e : E.ring ≃ₐ[R] B), E.point = φ.comp e.toAlgHom := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType R B)
  let e : (MvPolynomial (Fin n) R ⧸ RingHom.ker f) ≃ₐ[R] B :=
    Ideal.quotientKerAlgEquivOfSurjective hf
  exact ⟨⟨n, RingHom.ker f, Algebra.Etale.of_equiv e.symm, φ.comp e.toAlgHom⟩, e, rfl⟩

noncomputable instance instCategoryEtaleNbhd : Category.{u} (EtaleNbhd R Ω) where
  Hom E E' := {a : E.ring →ₐ[R] E'.ring // E'.point.comp a = E.point}
  id E := ⟨AlgHom.id R _, AlgHom.comp_id _⟩
  comp a b := ⟨b.1.comp a.1, by rw [← AlgHom.comp_assoc, b.2, a.2]⟩

-- A morphism from an algebra map to an étale algebra with a point.
theorem exists_hom (E : EtaleNbhd R Ω) (B : Type u) [CommRing B] [Algebra R B] [Algebra.Etale R B]
    (φ : B →ₐ[R] Ω) (a : E.ring →ₐ[R] B) (ha : φ.comp a = E.point) :
    ∃ (E' : EtaleNbhd R Ω) (f : E ⟶ E') (e : E'.ring ≃ₐ[R] B), E'.point = φ.comp e.toAlgHom ∧
      ∀ x, e (f.1 x) = a x := by
  obtain ⟨E', e, he⟩ := exists_equiv B φ
  refine ⟨E', ⟨e.symm.toAlgHom.comp a, ?_⟩, e, he, fun x ↦ e.apply_symm_apply (a x)⟩
  rw [he, ← ha]
  ext x
  simp

instance instIsFilteredEtaleNbhd : IsFiltered (EtaleNbhd R Ω) where
  nonempty := by
    obtain ⟨E, -⟩ := exists_equiv (Ω := Ω) R (Algebra.ofId R Ω)
    exact ⟨E⟩
  cocone_objs E E' := by
    let φ : E.ring ⊗[R] E'.ring →ₐ[R] Ω :=
      Algebra.TensorProduct.lift E.point E'.point fun _ _ ↦ Commute.all _ _
    have : Algebra.Etale R (E.ring ⊗[R] E'.ring) := .comp R E.ring _
    obtain ⟨E'', e, he⟩ := exists_equiv (E.ring ⊗[R] E'.ring) φ
    refine ⟨E'', ⟨e.symm.toAlgHom.comp Algebra.TensorProduct.includeLeft, ?_⟩,
      ⟨e.symm.toAlgHom.comp Algebra.TensorProduct.includeRight, ?_⟩, trivial⟩
    · rw [he]
      refine AlgHom.ext fun x ↦ ?_
      change φ (e (e.symm (x ⊗ₜ 1))) = _
      rw [e.apply_symm_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    · rw [he]
      refine AlgHom.ext fun x ↦ ?_
      change φ (e (e.symm (1 ⊗ₜ x))) = _
      rw [e.apply_symm_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  cocone_maps E E' a b := by
    obtain ⟨B, _, _, _, i, φ, hi, hφ⟩ := exists_coequalizer a.1 b.1 E'.point (a.2.trans b.2.symm)
    obtain ⟨E'', f, e, -, hf⟩ := exists_hom E' B φ i hφ
    refine ⟨E'', f, Subtype.ext (AlgHom.ext fun x ↦ e.injective ?_)⟩
    change e (f.1 (a.1 x)) = e (f.1 (b.1 x))
    rw [hf, hf]
    exact DFunLike.congr_fun hi x

variable (R Ω) in
-- The étale neighbourhoods as a filtered diagram of rings.
noncomputable def diagram : EtaleNbhd R Ω ⥤ CommRingCat.{u} where
  obj E := CommRingCat.of E.ring
  map f := CommRingCat.ofHom f.1.toRingHom

variable {c : Cocone (diagram R Ω)} (hc : IsColimit c)

-- The cocone of points.
noncomputable def pointCocone : Cocone (diagram R Ω) where
  pt := CommRingCat.of Ω
  ι :=
    { app := fun E ↦ CommRingCat.ofHom E.point.toRingHom
      naturality := fun E E' f ↦ by
        ext x
        exact DFunLike.congr_fun f.2 x }

-- The map from an étale neighbourhood to the colimit.
noncomputable def toColim (c : Cocone (diagram R Ω)) (E : EtaleNbhd R Ω) : E.ring →+* c.pt :=
  (c.ι.app E).hom

theorem toColim_map (c : Cocone (diagram R Ω)) {E E' : EtaleNbhd R Ω} (g : E ⟶ E') (x : E.ring) :
    toColim c E' (g.1 x) = toColim c E x := ι_map (c := c) g x

include hc in
theorem exists_toColim_finite {ι : Type*} [Finite ι] (x : ι → c.pt) :
    ∃ (E : EtaleNbhd R Ω) (y : ι → E.ring), ∀ i, toColim c E (y i) = x i := by
  obtain ⟨E₀⟩ := (inferInstance : IsFiltered (EtaleNbhd R Ω)).nonempty
  obtain ⟨E, -, y, hy⟩ := exists_rep_finite hc x E₀
  exact ⟨E, y, hy⟩

include hc in
theorem exists_toColim (x : c.pt) : ∃ (E : EtaleNbhd R Ω) (y : E.ring), toColim c E y = x :=
  exists_rep hc x

-- The map from the colimit of the étale neighbourhoods to `Ω`.
noncomputable def evalΩ : c.pt →+* Ω := (hc.desc pointCocone).hom

theorem evalΩ_toColim (E : EtaleNbhd R Ω) (x : E.ring) :
    evalΩ hc (toColim c E x) = E.point x :=
  congrArg (fun t : (diagram R Ω).obj E ⟶ CommRingCat.of Ω ↦ t.hom x) (hc.fac pointCocone E)

theorem evalΩ_comp_toColim (E : EtaleNbhd R Ω) :
    (evalΩ hc).comp (toColim c E) = E.point.toRingHom :=
  RingHom.ext (evalΩ_toColim hc E)

include hc in
-- **Lifting of simple roots.** A simple root in `Ω` of a monic polynomial over the colimit of the
-- étale neighbourhoods lifts to a root.
theorem exists_root (f : Polynomial c.pt) (hf : f.Monic) (α : Ω)
    (h0 : f.eval₂ (evalΩ hc) α = 0) (h1 : f.derivative.eval₂ (evalΩ hc) α ≠ 0) :
    ∃ a : c.pt, f.eval a = 0 ∧ evalΩ hc a = α := by
  -- the coefficients come from one étale neighbourhood
  obtain ⟨E, b, hb⟩ := exists_toColim_finite hc fun i : Fin (f.natDegree + 1) ↦ f.coeff i
  have hl : f ∈ Polynomial.lifts (toColim c E) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n < f.natDegree + 1
    · exact ⟨b ⟨n, hn⟩, hb ⟨n, hn⟩⟩
    · exact ⟨0, by rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]⟩
  obtain ⟨F, hFf, -, hF⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hf
  subst hFf
  rw [Polynomial.eval₂_map, evalΩ_comp_toColim] at h0
  rw [Polynomial.derivative_map, Polynomial.eval₂_map, evalΩ_comp_toColim] at h1
  obtain ⟨B, _, _, _, i, φ, x, hφ, hφx, hx⟩ := exists_etale_root E.point F hF α h0 h1
  obtain ⟨E', g, e, he, hg⟩ := exists_hom E B φ i hφ
  refine ⟨toColim c E' (e.symm x), ?_, ?_⟩
  · have h2 : F.eval₂ g.1.toRingHom (e.symm x) = 0 := by
      apply e.injective
      rw [map_zero, ← hx]
      refine (Polynomial.hom_eval₂ F g.1.toRingHom e.toAlgHom.toRingHom (e.symm x)).trans ?_
      congr 1
      · exact RingHom.ext hg
      · exact e.apply_symm_apply x
    have h3 := congrArg (toColim c E') h2
    rw [map_zero, Polynomial.hom_eval₂] at h3
    rw [Polynomial.eval_map, ← h3]
    congr 1
    exact RingHom.ext fun y ↦ (toColim_map c g y).symm
  · rw [evalΩ_toColim, he]
    change φ (e (e.symm x)) = α
    rw [e.apply_symm_apply, hφx]

include hc in
theorem isUnit_of_evalΩ_ne_zero (x : c.pt) (hx : evalΩ hc x ≠ 0) : IsUnit x := by
  obtain ⟨E, y, rfl⟩ := exists_toColim hc x
  rw [evalΩ_toColim] at hx
  obtain ⟨B, _, _, _, i, φ, hφ, hu⟩ := exists_etale_isUnit E.point y hx
  obtain ⟨E', g, e, he, hg⟩ := exists_hom E B φ i hφ
  rw [← toColim_map c g]
  refine IsUnit.map _ ?_
  rw [← hg] at hu
  exact (MulEquiv.isUnit_map e).1 hu

include hc in
theorem isLocalRing : IsLocalRing c.pt := by
  have : Nontrivial c.pt := (evalΩ hc).domain_nontrivial
  refine .of_nonunits_add fun a b ha hb hab ↦ ?_
  have ha' : evalΩ hc a = 0 := by
    by_contra h
    exact ha (isUnit_of_evalΩ_ne_zero hc a h)
  have hb' : evalΩ hc b = 0 := by
    by_contra h
    exact hb (isUnit_of_evalΩ_ne_zero hc b h)
  have h1 := hab.map (evalΩ hc)
  rw [map_add, ha', hb', add_zero] at h1
  exact not_isUnit_zero h1

include hc in
theorem isLocalHom_evalΩ : IsLocalHom (evalΩ hc) :=
  ⟨fun a ha ↦ isUnit_of_evalΩ_ne_zero hc a ha.ne_zero⟩

include hc in
-- The colimit of the étale neighbourhoods of a field-valued point is a henselian local ring.
theorem henselianLocalRing : HenselianLocalRing c.pt := by
  have := isLocalRing hc
  have hloc := isLocalHom_evalΩ hc
  have hker : ∀ x, x ∈ IsLocalRing.maximalIdeal c.pt ↔ evalΩ hc x = 0 := fun x ↦ by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    refine ⟨fun h ↦ ?_, fun h h' ↦ ?_⟩
    · by_contra h'
      exact h (isUnit_of_evalΩ_ne_zero hc x h')
    · have := h'.map (evalΩ hc)
      rw [h] at this
      exact not_isUnit_zero this
  refine ⟨fun f hf a₀ h₁ h₂ ↦ ?_⟩
  obtain ⟨a, ha, haα⟩ := exists_root hc f hf (evalΩ hc a₀)
    (by rw [Polynomial.eval₂_at_apply]; exact (hker _).1 h₁)
    (by rw [Polynomial.eval₂_at_apply]; exact (h₂.map (evalΩ hc)).ne_zero)
  refine ⟨a, ha, (hker _).2 ?_⟩
  rw [map_sub, haα, sub_self]

-- Over a separably closed field the colimit of the étale neighbourhoods is strictly henselian.
theorem isSepClosed_residueField [IsSepClosed Ω] :
    letI := isLocalRing hc
    IsSepClosed (IsLocalRing.ResidueField c.pt) := by
  let _ := isLocalRing hc
  have hloc := isLocalHom_evalΩ hc
  let ev : IsLocalRing.ResidueField c.pt →+* Ω := IsLocalRing.ResidueField.lift (evalΩ hc)
  refine IsSepClosed.of_exists_root _ fun p hp hirr hsep ↦ ?_
  obtain ⟨f, hf, -, hfm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ IsLocalRing.residue_surjective p)) hp
  obtain ⟨α, hα⟩ := IsSepClosed.exists_eval₂_eq_zero ev p
    (Polynomial.degree_pos_of_irreducible hirr).ne' hsep
  have hev : ev.comp (IsLocalRing.residue c.pt) = evalΩ hc :=
    IsLocalRing.ResidueField.lift_comp_residue _
  have hd : p.derivative.eval₂ ev α ≠ 0 := hsep.eval₂_derivative_ne_zero ev hα
  subst hf
  rw [Polynomial.eval₂_map, hev] at hα
  rw [Polynomial.derivative_map, Polynomial.eval₂_map, hev] at hd
  obtain ⟨a, ha, -⟩ := exists_root hc f hfm α hα hd
  refine ⟨IsLocalRing.residue c.pt a, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, ha, map_zero]

end EtaleNbhd

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
