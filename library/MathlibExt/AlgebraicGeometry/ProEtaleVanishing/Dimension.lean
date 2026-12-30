/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.Points

/-!
# Transcendence degrees of points

Points of objects étale over a smooth scheme of relative dimension `d` over a field have residue
fields of transcendence degree `≤ d`, and the degree drops under strict specialisation.
-/

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Abelian
open TopologicalSpace

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

section Algebra

variable {k : Type*} [Field k]

-- A domain and its fraction field have the same transcendence degree.
theorem trdeg_fractionRing_eq {D L : Type u} [CommRing D] [IsDomain D] [Algebra k D] [Field L]
    [Algebra D L] [Algebra k L] [IsScalarTower k D L] [IsFractionRing D L] :
    Algebra.trdeg k L = Algebra.trdeg k D := by
  have : FaithfulSMul D L :=
    (faithfulSMul_iff_algebraMap_injective D L).2 (IsFractionRing.injective D L)
  have : Algebra.IsAlgebraic D L := IsLocalization.isAlgebraic L (nonZeroDivisors D)
  have h := trdeg_add_eq k D (A := L)
  rw [trdeg_eq_zero (R := D) (A := L), add_zero] at h
  exact h.symm

-- **Dimension drops along a nonzero prime.**
theorem trdeg_quotient_lt {D : Type u} [CommRing D] [IsDomain D] [Algebra k D]
    [Algebra.FiniteType k D] (Q : Ideal D) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    Algebra.trdeg k (D ⧸ Q) < Algebra.trdeg k D := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (D ⧸ Q)
  have hfin : Algebra.trdeg k (D ⧸ Q) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have hsfin : Finite s := by
    rw [← Cardinal.mk_lt_aleph0_iff, hs.cardinalMk_eq_trdeg]
    exact hfin
  choose x hx using fun i : s ↦ Ideal.Quotient.mk_surjective (I := Q) i.1
  have hxind : AlgebraicIndependent k x := by
    refine AlgebraicIndependent.of_comp (Ideal.Quotient.mkₐ k Q) ?_
    have : (Ideal.Quotient.mkₐ k Q) ∘ x = Subtype.val := funext hx
    rw [this]
    exact hs.1
  rw [← hs.cardinalMk_eq_trdeg]
  refine lt_of_le_of_ne hxind.cardinalMk_le_trdeg fun heq ↦ ?_
  have hb := hxind.isTranscendenceBasis_of_trdeg_le_of_finite heq.ge
  have halg := hb.isAlgebraic
  obtain ⟨a, haQ, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  have h1 := Ideal.under_ne_bot_of_algebraic_mem (R := Algebra.adjoin k (Set.range x)) ha0 haQ
    (halg.isAlgebraic a)
  obtain ⟨c, hcQ, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  obtain ⟨P, rfl⟩ := hxind.aevalEquiv.surjective c
  have hP : P ≠ 0 := fun h ↦ hc0 (by rw [h, map_zero])
  have h2 : MvPolynomial.aeval (Subtype.val : s → D ⧸ Q) P = 0 := by
    have h3 : Ideal.Quotient.mk Q ((hxind.aevalEquiv P : Algebra.adjoin k (Set.range x)) : D) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 hcQ
    rw [AlgebraicIndependent.aevalEquiv_apply_coe] at h3
    rw [← h3, ← funext hx]
    change _ = Ideal.Quotient.mkₐ k Q (MvPolynomial.aeval x P)
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  exact hP (hs.1.eq_zero_of_aeval_eq_zero P h2)

-- **Dimension drops under specialisation**, for residue fields of a finitely generated algebra.
theorem trdeg_residueField_lt {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    {p q : Ideal R} [p.IsPrime] [q.IsPrime] (h : p < q) :
    Algebra.trdeg k q.ResidueField < Algebra.trdeg k p.ResidueField := by
  rw [trdeg_fractionRing_eq (D := R ⧸ q), trdeg_fractionRing_eq (D := R ⧸ p)]
  let Q := q.map (Ideal.Quotient.mkₐ k p)
  have hker : RingHom.ker (Ideal.Quotient.mkₐ k p : R →+* R ⧸ p) ≤ q := by
    change RingHom.ker (Ideal.Quotient.mk p) ≤ q
    rw [Ideal.mk_ker]
    exact h.le
  have hQ : Q.IsPrime := Ideal.map_isPrime_of_surjective (Ideal.Quotient.mkₐ_surjective k p) hker
  have hQ0 : Q ≠ ⊥ := by
    intro hQ0
    refine h.not_ge fun a ha ↦ ?_
    have h1 : Ideal.Quotient.mkₐ k p a ∈ Q := Ideal.mem_map_of_mem _ ha
    rw [hQ0, Ideal.mem_bot] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.1 h1
  rw [← (DoubleQuot.quotQuotEquivQuotOfLEₐ k h.le).trdeg_eq]
  exact trdeg_quotient_lt Q hQ0

-- Residue fields of a polynomial ring in `d` variables over a quotient of `k` have transcendence
-- degree at most `d`.
theorem trdeg_residueField_mvPolynomial_le {R : Type u} [CommRing R] [Algebra k R]
    (hR : Function.Surjective (algebraMap k R)) (d : ℕ) (P : Ideal (MvPolynomial (Fin d) R))
    [P.IsPrime] : Algebra.trdeg k P.ResidueField ≤ d := by
  let s : Set P.ResidueField := Set.range fun i : Fin d ↦
    algebraMap (MvPolynomial (Fin d) R) P.ResidueField (MvPolynomial.X i)
  have hmem : ∀ a : MvPolynomial (Fin d) R,
      algebraMap _ P.ResidueField a ∈ Algebra.adjoin k s := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r =>
      obtain ⟨c, rfl⟩ := hR r
      have h1 : algebraMap (MvPolynomial (Fin d) R) P.ResidueField
          (MvPolynomial.C (algebraMap k R c)) = algebraMap k P.ResidueField c := by
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
          ← IsScalarTower.algebraMap_apply]
      rw [h1]
      exact Subalgebra.algebraMap_mem _ c
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul_X a i ha =>
      rw [map_mul]
      exact mul_mem ha (Algebra.subset_adjoin ⟨i, rfl⟩)
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k s) P.ResidueField := by
    refine ⟨fun c ↦ ?_⟩
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin d) R ⧸ P) c
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have ha : algebraMap (MvPolynomial (Fin d) R ⧸ P) P.ResidueField (Ideal.Quotient.mk P a) =
        algebraMap _ P.ResidueField a := (IsScalarTower.algebraMap_apply _ _ _ a).symm
    have hb : algebraMap (MvPolynomial (Fin d) R ⧸ P) P.ResidueField (Ideal.Quotient.mk P b) =
        algebraMap _ P.ResidueField b := (IsScalarTower.algebraMap_apply _ _ _ b).symm
    have hb0 : algebraMap _ P.ResidueField b ≠ 0 := by
      rw [← hb]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    rw [ha, hb]
    refine ⟨Polynomial.C ⟨_, hmem b⟩ * Polynomial.X - Polynomial.C ⟨_, hmem a⟩, ?_, ?_⟩
    · intro h0
      have h1 := congrArg (Polynomial.eval 0 ∘ Polynomial.derivative) h0
      simp only [Function.comp_apply, Polynomial.derivative_sub, Polynomial.derivative_C_mul_X,
        Polynomial.derivative_C, sub_zero, Polynomial.eval_C, Polynomial.derivative_zero,
        Polynomial.eval_zero] at h1
      exact hb0 (congrArg Subtype.val h1)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change algebraMap _ P.ResidueField b * (algebraMap _ P.ResidueField a /
        algebraMap _ P.ResidueField b) - algebraMap _ P.ResidueField a = 0
      rw [mul_div_cancel₀ _ hb0, sub_self]
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := k) (A := P.ResidueField) (s := s)).trans ?_
  have h1 := Cardinal.mk_range_le_lift (f := fun i : Fin d ↦
    algebraMap (MvPolynomial (Fin d) R) P.ResidueField (MvPolynomial.X i))
  rw [Cardinal.lift_uzero, Cardinal.mk_fin, Cardinal.lift_natCast] at h1
  exact h1

end Algebra

section Schemes

variable {k : Type u} [Field k]

-- The residue field at a point of an affine open is the residue field of the corresponding prime,
-- as algebras over `k`.
theorem trdeg_residueField_eq {Y : Scheme.{u}} (φ : k →+* Γ(Y, ⊤)) {V : Y.Opens}
    (hV : IsAffineOpen V) (y : Y) (hy : y ∈ V) :
    @Algebra.trdeg k (Y.residueField y) _ _ ((Y.evaluation ⊤ y trivial).hom.comp φ).toAlgebra =
      @Algebra.trdeg k (hV.primeIdealOf ⟨y, hy⟩).asIdeal.ResidueField _ _
        (((algebraMap Γ(Y, V) (hV.primeIdealOf ⟨y, hy⟩).asIdeal.ResidueField).comp
          ((Y.presheaf.map (homOfLE le_top).op).hom.comp φ)).toAlgebra) := by
  let P := (hV.primeIdealOf ⟨y, hy⟩).asIdeal
  let _ : Algebra Γ(Y, V) (Y.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y, hy⟩
  have hloc : IsLocalization.AtPrime (Y.presheaf.stalk y) P := hV.isLocalization_stalk ⟨y, hy⟩
  let e₁ : Y.presheaf.stalk y ≃ₐ[Γ(Y, V)] Localization.AtPrime P :=
    IsLocalization.algEquiv P.primeCompl _ _
  let e₂ : IsLocalRing.ResidueField (Y.presheaf.stalk y) ≃+* P.ResidueField :=
    IsLocalRing.ResidueField.mapEquiv e₁.toRingEquiv
  let _ : Algebra k (Y.residueField y) := ((Y.evaluation ⊤ y trivial).hom.comp φ).toAlgebra
  let _ : Algebra k P.ResidueField := (((algebraMap Γ(Y, V) P.ResidueField).comp
    ((Y.presheaf.map (homOfLE le_top).op).hom.comp φ)).toAlgebra)
  let e : Y.residueField y ≃ₐ[k] P.ResidueField :=
    { e₂ with
      commutes' := fun c ↦ by
        change e₂ (Y.residue y (Y.presheaf.germ ⊤ y trivial (φ c))) =
          algebraMap Γ(Y, V) P.ResidueField (Y.presheaf.map (homOfLE le_top).op (φ c))
        rw [← Y.presheaf.germ_res (homOfLE le_top) y hy, ConcreteCategory.comp_apply]
        change IsLocalRing.residue _ (e₁ (algebraMap Γ(Y, V) (Y.presheaf.stalk y) _)) = _
        rw [AlgEquiv.commutes]
        rfl }
  exact e.trdeg_eq

end Schemes

section

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}

theorem trdegAt_eq_of_isAlgebraic {U W : X.left.ProEt} (g : W ⟶ U) (w : (toScheme X.left).obj W)
    (h : @Algebra.IsAlgebraic _ _ _ _ (((toScheme X.left).map g).residueFieldMap w).hom.toAlgebra) :
    trdegAt X W w = trdegAt X U ((toScheme X.left).map g w) := by
  let _ := (toResidue X U ((toScheme X.left).map g w)).toAlgebra
  let _ := (toResidue X W w).toAlgebra
  let _ := (((toScheme X.left).map g).residueFieldMap w).hom.toAlgebra
  have : IsScalarTower k (((toScheme X.left).obj U).residueField ((toScheme X.left).map g w))
      (((toScheme X.left).obj W).residueField w) :=
    IsScalarTower.of_algebraMap_eq' (toResidue_map g w).symm
  have : FaithfulSMul k (((toScheme X.left).obj U).residueField ((toScheme X.left).map g w)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have : FaithfulSMul (((toScheme X.left).obj U).residueField ((toScheme X.left).map g w))
      (((toScheme X.left).obj W).residueField w) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have h1 := trdeg_add_eq k (((toScheme X.left).obj U).residueField ((toScheme X.left).map g w))
    (A := ((toScheme X.left).obj W).residueField w)
  rw [trdeg_eq_zero (R := ((toScheme X.left).obj U).residueField ((toScheme X.left).map g w))
    (A := ((toScheme X.left).obj W).residueField w), add_zero] at h1
  exact h1.symm

theorem finiteType_sections [LocallyOfFiniteType X.hom] {U : X.left.ProEt} (hU : Good X U)
    {V : ((toScheme X.left).obj U).Opens} (hV : IsAffineOpen V) :
    @Algebra.FiniteType k Γ((toScheme X.left).obj U, V) _ _
      (((((toScheme X.left).obj U).presheaf.map (homOfLE le_top).op).hom.comp
        ((U.hom ≫ X.hom).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))).toAlgebra := by
  have h1 : Etale (U.hom : (toScheme X.left).obj U ⟶ X.left) := hU.1
  have h2 : LocallyOfFiniteType (U.hom ≫ X.hom) := inferInstance
  have h3 := LocallyOfFiniteType.finiteType_appLE (U.hom ≫ X.hom) (isAffineOpen_top _) hV
    (le_top : V ≤ ⊤)
  have h4 : RingHom.FiniteType (Scheme.ΓSpecIso (.of k)).inv.hom :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective
  have h5 : (((((toScheme X.left).obj U).presheaf.map (homOfLE le_top).op).hom.comp
      (U.hom ≫ X.hom).appTop.hom).comp (Scheme.ΓSpecIso (.of k)).inv.hom).FiniteType :=
    RingHom.FiniteType.comp h3 h4
  exact h5

theorem trdegAt_lt_of_specializes [LocallyOfFiniteType X.hom] {U : X.left.ProEt} (hU : Good X U)
    {z z' : (toScheme X.left).obj U} (h : z ⤳ z') (hne : z ≠ z') :
    trdegAt X U z' < trdegAt X U z := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hz'V, -⟩ :=
    ((toScheme X.left).obj U).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z')
      isOpen_univ
  have hzV : z ∈ V := h.mem_open V.isOpen hz'V
  let φ : k →+* Γ((toScheme X.left).obj U, ⊤) :=
    (U.hom ≫ X.hom).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have e1 := trdeg_residueField_eq φ hV z hzV
  have e2 := trdeg_residueField_eq φ hV z' hz'V
  unfold trdegAt toResidue
  change @Algebra.trdeg k _ _ _ ((((toScheme X.left).obj U).evaluation ⊤ z' trivial).hom.comp
      φ).toAlgebra <
    @Algebra.trdeg k _ _ _ ((((toScheme X.left).obj U).evaluation ⊤ z trivial).hom.comp
      φ).toAlgebra
  rw [e1, e2]
  let _ : Algebra k Γ((toScheme X.left).obj U, V) :=
    (((((toScheme X.left).obj U).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom.comp φ)).toAlgebra
  have := finiteType_sections hU hV
  have hsp : hV.primeIdealOf ⟨z, hzV⟩ ⤳ hV.primeIdealOf ⟨z', hz'V⟩ := by
    have h1 : (⟨z, hzV⟩ : V) ⤳ ⟨z', hz'V⟩ := (Topology.IsInducing.subtypeVal.specializes_iff).1 h
    exact h1.map hV.isoSpec.hom.continuous
  have hlt : (hV.primeIdealOf ⟨z, hzV⟩).asIdeal < (hV.primeIdealOf ⟨z', hz'V⟩).asIdeal := by
    refine lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes _ _).2 hsp) fun heq ↦ hne ?_
    have h1 : hV.primeIdealOf ⟨z, hzV⟩ = hV.primeIdealOf ⟨z', hz'V⟩ := PrimeSpectrum.ext heq
    have h2 := congrArg Subtype.val (hV.isoSpec.hom.homeomorph.injective h1)
    exact h2
  exact trdeg_residueField_lt hlt

theorem eq_top_of_mem {V : (Spec (.of k)).Opens} {y : Spec (.of k)} (hy : y ∈ V) : V = ⊤ := by
  refine eq_top_iff.2 fun y' _ ↦ ?_
  have : Subsingleton (PrimeSpectrum k) := inferInstance
  rw [Subsingleton.elim y' y]
  exact hy

theorem trdegAt_terminal_le (d : ℕ) [SmoothOfRelativeDimension d X.hom] (x : X.left) :
    trdegAt X (terminalObj X.left) x ≤ d := by
  obtain ⟨U₀, hU₀, V₀, hV₀, hx, e, hsm⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := X.hom) x
  have hU₀top : U₀ = ⊤ := eq_top_of_mem (e hx)
  subst hU₀top
  obtain ⟨g, hgC, hg⟩ := hsm.exists_etale_mvPolynomial
  let φ : k →+* Γ(X.left, ⊤) :=
    ((𝟙 X.left) ≫ X.hom).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have e1 := trdeg_residueField_eq φ hV₀ x hx
  unfold trdegAt toResidue
  change @Algebra.trdeg k _ _ _ ((X.left.evaluation ⊤ x trivial).hom.comp φ).toAlgebra ≤ d
  rw [e1]
  let P := (hV₀.primeIdealOf ⟨x, hx⟩).asIdeal
  let R := Γ(Spec (.of k), ⊤)
  let _ : Algebra k R := (Scheme.ΓSpecIso (.of k)).inv.hom.toAlgebra
  have hR : Function.Surjective (algebraMap k R) :=
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective
  let _ : Algebra (MvPolynomial (Fin d) R) Γ(X.left, V₀) := g.toAlgebra
  have hEt : Algebra.Etale (MvPolynomial (Fin d) R) Γ(X.left, V₀) := hg
  let P' := P.under (MvPolynomial (Fin d) R)
  have : P.LiesOver P' := ⟨rfl⟩
  let _ := Localization.AtPrime.algebraOfLiesOver P' P
  have : Algebra.IsUnramifiedAt (MvPolynomial (Fin d) R) P :=
    Algebra.FormallyUnramified.comp _ Γ(X.left, V₀) _
  have hfin : Module.Finite P'.ResidueField P.ResidueField := inferInstance
  have halg : Algebra.IsAlgebraic P'.ResidueField P.ResidueField := Algebra.IsAlgebraic.of_finite _
    _
  let _ : Algebra k P.ResidueField := (((algebraMap Γ(X.left, V₀) P.ResidueField).comp
    ((X.left.presheaf.map (homOfLE (le_top : V₀ ≤ ⊤)).op).hom.comp φ)).toAlgebra)
  have htower : IsScalarTower k P'.ResidueField P.ResidueField := by
    refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d) R) P'.ResidueField c,
      ← IsScalarTower.algebraMap_apply (MvPolynomial (Fin d) R) P'.ResidueField P.ResidueField,
      IsScalarTower.algebraMap_apply (MvPolynomial (Fin d) R) Γ(X.left, V₀) P.ResidueField]
    change algebraMap Γ(X.left, V₀) P.ResidueField (X.left.presheaf.map _ (φ c)) =
      algebraMap Γ(X.left, V₀) P.ResidueField (g (MvPolynomial.C (algebraMap k R c)))
    congr 1
    have h2 := RingHom.congr_fun hgC (algebraMap k R c)
    rw [RingHom.comp_apply] at h2
    rw [h2]
    simp only [φ, Category.id_comp, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply]
    rfl
  have : FaithfulSMul k P'.ResidueField :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have : FaithfulSMul P'.ResidueField P.ResidueField :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have h1 := trdeg_add_eq k P'.ResidueField (A := P.ResidueField)
  rw [trdeg_eq_zero (R := P'.ResidueField) (A := P.ResidueField), add_zero] at h1
  rw [← h1]
  exact trdeg_residueField_mvPolynomial_le hR d P' 

theorem trdegAt_le (d : ℕ) [SmoothOfRelativeDimension d X.hom] {U : X.left.ProEt} (hU : Good X U)
    (z : (toScheme X.left).obj U) : trdegAt X U z ≤ d := by
  have h1 : Etale ((toScheme X.left).map (toTerminal U)) := hU.1
  have h2 : @Algebra.IsSeparable _ _ _ _
      (((toScheme X.left).map (toTerminal U)).residueFieldMap z).hom.toAlgebra := inferInstance
  let _ := (((toScheme X.left).map (toTerminal U)).residueFieldMap z).hom.toAlgebra
  have h3 : Algebra.IsAlgebraic (((toScheme X.left).obj (terminalObj X.left)).residueField
      (((toScheme X.left).map (toTerminal U)) z)) (((toScheme X.left).obj U).residueField z) :=
    Algebra.IsSeparable.isAlgebraic _ _
  rw [trdegAt_eq_of_isAlgebraic (toTerminal U) z h3]
  exact trdegAt_terminal_le d _

end

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
