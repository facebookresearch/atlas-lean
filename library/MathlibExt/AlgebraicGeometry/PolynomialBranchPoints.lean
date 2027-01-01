/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import MathlibExt.AlgebraicGeometry.ProjectiveSpace
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.Unramified.LocalStructure
import MathlibExt.Algebra.Polynomial.EtaleAwayDerivative
import MathlibExt.AlgebraicGeometry.ProjSpace.Basic
import MathlibExt.AlgebraicGeometry.ProjectiveSpectrum.IsIntegral

/-!
# Branch points of a polynomial map of the projective line

We use properness to extend the map, so the supplied affine coordinate need not be a
standard chart. The standard charts serve only to show that the stalks are valuation
rings. The étale locus on the supplied chart gives both dominance and finite fibres.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.PolynomialBranchPoints

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ProjectiveSpace

universe u

/-- The target open obtained by deleting the values of `p` at roots of `p.derivative`
from the affine chart `j`. When the derivative is nonzero and the chart is the complement
of infinity, this is precisely the complement of infinity and the critical values.
Repeating a factor according to its root multiplicity does not change the basic open. -/
def branchValueComplement {k : Type u} [Field k] (p : Polynomial k)
    (j : Spec (CommRingCat.of (Polynomial k)) ⟶ (projectiveSpace k 1).left)
    [IsOpenImmersion j] : (projectiveSpace k 1).left.Opens :=
  j ''ᵁ PrimeSpectrum.basicOpen
    ((p.derivative.roots.map fun r ↦ Polynomial.X - Polynomial.C (p.eval r)).prod)

section Charts

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma line_integral (k : Type u) [Field k] : IsIntegral (projectiveSpace k 1).left :=
  Proj.isIntegral_of_isDomain (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) k)
    ⟨1, one_pos, MvPolynomial.X 0, ProjSpace.X_mem_one k 1 0, MvPolynomial.X_ne_zero _⟩

-- On the chart where Xᵢ is nonzero only the other ratio is needed as a generator.
open scoped ProjSpace in
private lemma chart_principal (k : Type u) [Field k] (i : Fin (1 + 1)) :
    IsPrincipalIdealRing (HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) k) (MvPolynomial.X i)) := by
  let r := ProjSpace.ratio k 1 i
  let j : Fin (1 + 1) := if i = 0 then 1 else 0
  apply IsPrincipalIdealRing.of_surjective (Polynomial.aeval (R := k) (r j))
  rw [← AlgHom.range_eq_top, eq_top_iff, ← ProjSpace.adjoin_range_ratio k 1 i]
  apply Algebra.adjoin_le
  rintro _ ⟨l, rfl⟩
  have h : ∀ a b : Fin 2, b = a ∨ b = (if a = 0 then 1 else 0) := by decide
  rcases show l = i ∨ l = j from h i l with rfl | rfl
  · rw [ProjSpace.ratio_self]
    exact one_mem _
  · exact ⟨Polynomial.X, Polynomial.aeval_X _⟩

private lemma line_principal (k : Type u) [Field k] (x : (projectiveSpace k 1).left) :
    IsPrincipalIdealRing ((projectiveSpace k 1).left.presheaf.stalk x) := by
  let c := (ProjSpace.affineOpenCover k 1).openCover
  obtain ⟨i, y, rfl⟩ := c.exists_eq x
  change Fin (1 + 1) at i
  let R := HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) k)
    (MvPolynomial.X i)
  have : IsPrincipalIdealRing R := chart_principal k i
  let q : PrimeSpectrum R := y
  have : IsPrincipalIdealRing (Localization.AtPrime q.asIdeal) := by
    constructor
    intro I
    rw [← IsLocalization.map_under q.asIdeal.primeCompl _ I]
    exact Submodule.IsPrincipal.map_ringHom _ inferInstance
  have : IsPrincipalIdealRing ((c.X i).presheaf.stalk y) :=
    IsPrincipalIdealRing.of_surjective (StructureSheaf.stalkIso R q)
      (StructureSheaf.stalkIso R q).surjective
  have : IsOpenImmersion (c.f i) :=
    inferInstanceAs (IsOpenImmersion (Proj.awayι _ _ (ProjSpace.X_mem_one k 1 i) one_pos))
  let e := inv ((c.f i).stalkMap y)
  exact IsPrincipalIdealRing.of_surjective e.hom ((ConcreteCategory.isIso_iff_bijective e).mp
    (by unfold e; infer_instance)).2

end Charts

-- Extend the generic value over a valuation ring by the valuative criterion.
private lemma lift_stalk {P S : Scheme.{u}} [IsIntegral P] (π : P ⟶ S) [UniversallyClosed π]
    (x : P) [ValuationRing (P.presheaf.stalk x)] (g : P.PartialMap P) [g.IsOver π π] :
    ∃ l : Spec (P.presheaf.stalk x) ⟶ P,
      Spec.map (P.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ l =
        g.fromFunctionField ∧ l ≫ π = P.fromSpecStalk x ≫ π := by
  have hvc : ValuativeCriterion.Existence π := by
    have h : UniversallyClosed π := ‹_›
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  let i := Spec.map (CommRingCat.ofHom (algebraMap (P.presheaf.stalk x) P.functionField))
  have he : P.presheaf.stalkSpecializes (genericPoint_specializes x) =
      CommRingCat.ofHom (algebraMap (P.presheaf.stalk x) P.functionField) := rfl
  have hi : i ≫ P.fromSpecStalk x = P.fromSpecStalk (genericPoint P) := by
    unfold i
    rw [← he, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have w : g.fromFunctionField ≫ π = i ≫ P.fromSpecStalk x ≫ π := by
    rw [← Category.assoc, hi]
    simp only [Scheme.PartialMap.fromFunctionField, Scheme.PartialMap.fromSpecStalkOfMem,
      Category.assoc, g.over π π, Scheme.Opens.fromSpecStalkOfMem_ι_assoc]
  rw [he]
  obtain ⟨l, h₁, h₂⟩ := (hvc {
    R := P.presheaf.stalk x
    commRing := inferInstanceAs (CommRing (P.presheaf.stalk x))
    domain := inferInstanceAs (IsDomain (P.presheaf.stalk x))
    valuationRing := inferInstanceAs (ValuationRing (P.presheaf.stalk x))
    K := P.functionField
    field := inferInstanceAs (Field P.functionField)
    algebra := stalkFunctionFieldAlgebra P x
    isFractionRing := inferInstanceAs (IsFractionRing (P.presheaf.stalk x) P.functionField)
    i₁ := g.fromFunctionField
    i₂ := P.fromSpecStalk x ≫ π
    commSq := ⟨w⟩ }).exists_lift
  exact ⟨l, h₁, h₂⟩

-- Spread the lift out around each point. Equality on the function field identifies
-- every resulting partial map with the given rational map.
private lemma domain_eq_top {P S : Scheme.{u}} [IsIntegral P] (π : P ⟶ S) [UniversallyClosed π]
    [LocallyOfFiniteType π]
    (hval : ∀ x : P, ValuationRing (P.presheaf.stalk x)) (g : P.PartialMap P) [g.IsOver π π] :
    g.toRationalMap.domain = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have := hval x
  obtain ⟨l, h₁, h₂⟩ := lift_stalk π x g
  let t := Scheme.PartialMap.ofFromSpecStalk π π l h₂
  have ht : x ∈ t.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk π π l h₂
  refine Scheme.RationalMap.mem_domain.mpr ⟨t, ht, ?_⟩
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  rw [Scheme.RationalMap.fromFunctionField_toRationalMap,
    Scheme.RationalMap.fromFunctionField_toRationalMap, ← h₁]
  have he : t.fromSpecStalkOfMem ht = l :=
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk π π l h₂
  rw [← he]
  unfold Scheme.PartialMap.fromFunctionField Scheme.PartialMap.fromSpecStalkOfMem
  rw [← Category.assoc]
  congr 1
  apply (cancel_mono t.domain.ι).mp
  rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

private lemma extend {P S A : Scheme.{u}} [IsIntegral P] [S.IsSeparated] (π : P ⟶ S)
    [IsProper π] (hval : ∀ x : P, ValuationRing (P.presheaf.stalk x)) (j : A ⟶ P)
    [IsOpenImmersion j] (a : A ⟶ P) (ha : a ≫ π = j ≫ π) :
    ∃ f : P ⟶ P, f ≫ π = π ∧ j ≫ f = a := by
  by_cases hA : Nonempty A
  swap
  · have : IsEmpty A := not_nonempty_iff.mp hA
    exact ⟨𝟙 P, Category.id_comp _, isInitialOfIsEmpty.hom_ext _ _⟩
  have : P.IsSeparated := by
    constructor
    rw [← Limits.terminal.comp_from π]
    infer_instance
  let g : P.PartialMap P := ⟨j.opensRange, j.opensRange.isOpen.dense (Set.range_nonempty _),
    j.isoOpensRange.inv ≫ a⟩
  have : g.IsOver π π := by
    constructor
    change (j.isoOpensRange.inv ≫ a) ≫ π = j.opensRange.ι ≫ π
    rw [Category.assoc, ha, ← Category.assoc, j.isoOpensRange_inv_comp]
  let t := g.toRationalMap.toPartialMap
  have : IsIso t.domain.ι := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    rw [Scheme.Opens.opensRange_ι]
    exact domain_eq_top π hval g
  refine ⟨inv t.domain.ι ≫ t.hom, ?_, ?_⟩
  · rw [Category.assoc, t.over π π, IsIso.inv_hom_id_assoc]
  · have hle : g.domain ≤ t.domain := g.le_domain_toRationalMap
    have h : g.domain.ι ≫ inv t.domain.ι = P.homOfLE hle := by
      rw [IsIso.comp_inv_eq, Scheme.homOfLE_ι]
    have he : P.homOfLE hle ≫ t.hom = g.hom := g.toPartialMap_toRationalMap_restrict
    apply (cancel_epi j.isoOpensRange.inv).mp
    rw [← Category.assoc, j.isoOpensRange_inv_comp]
    change g.domain.ι ≫ inv t.domain.ι ≫ t.hom = g.hom
    rw [← Category.assoc, h, he]

-- A nonempty étale image is dense, and its fibres are finite for a quasi-compact map.
-- Adding finitely many omitted source points preserves finiteness of the fibres.
private lemma finite_surjective {P D : Scheme.{u}} [IrreducibleSpace P] [Nonempty D]
    [CompactSpace D] [QuasiSeparatedSpace P] (f : P ⟶ P) [IsProper f] (d : D ⟶ P)
    [Etale (d ≫ f)] (hd : (Set.range d)ᶜ.Finite) : IsFinite f ∧ Surjective f := by
  have : LocallyQuasiFinite (d ≫ f) := by
    constructor
    intro U hU V hV e
    have he := (d ≫ f).etale_appLE hU hV e
    algebraize [((d ≫ f).appLE U V e).hom]
    rw [RingHom.QuasiFinite]
    infer_instance
  have : IsDominant (d ≫ f) :=
    ⟨(d ≫ f).isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have := IsDominant.of_comp d f
  refine ⟨?_, inferInstance⟩
  have : LocallyQuasiFinite f := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro y
    refine (hd.union (((d ≫ f).finite_preimage_singleton y).image d)).subset ?_
    intro x hx
    by_cases h : x ∈ Set.range d
    · obtain ⟨z, rfl⟩ := h
      exact Or.inr ⟨z, hx, rfl⟩
    · exact Or.inl h
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

private lemma unramified_restrict {P D : Scheme.{u}} (f : P ⟶ P) (d : D ⟶ P)
    [IsOpenImmersion d] [FormallyUnramified (d ≫ f)] (U : P.Opens)
    (h : (↑(f ⁻¹ᵁ U) : Set P) ⊆ Set.range d) : FormallyUnramified (f ∣_ U) := by
  have h' : Set.range (f ⁻¹ᵁ U).ι ⊆ Set.range d := by rwa [Scheme.Opens.range_ι]
  have : FormallyUnramified ((f ∣_ U) ≫ U.ι) := by
    rw [morphismRestrict_ι, ← IsOpenImmersion.lift_fac d _ h', Category.assoc]
    have : Etale (IsOpenImmersion.lift d _ h') := inferInstance
    have : FormallyUnramified (IsOpenImmersion.lift d _ h') := inferInstance
    exact MorphismProperty.comp_mem @FormallyUnramified _ _ ‹_› ‹_›
  exact FormallyUnramified.of_comp (f ∣_ U) U.ι

section Affine

open Polynomial

variable {k : Type u} [Field k]

private lemma affine_etale (p : k[X]) :
    Etale (Scheme.Opens.ι (X := Spec (CommRingCat.of k[X])) (PrimeSpectrum.basicOpen p.derivative) ≫
      Spec.map (CommRingCat.ofHom (aeval (R := k) p).toRingHom)) := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hp
  · have hd : p.derivative = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
    have : IsEmpty (Scheme.Opens.toScheme (X := Spec (CommRingCat.of k[X]))
        (PrimeSpectrum.basicOpen p.derivative)) := by
      rw [hd]
      constructor
      rintro ⟨x, hx⟩
      exact (PrimeSpectrum.mem_basicOpen _ _).mp hx (Submodule.zero_mem _)
    infer_instance
  · rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of k[X]), Category.assoc,
      ← Spec.map_comp]
    refine @Etale.etale_comp _ _ _ _ _ inferInstance ?_
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact etale_awayDerivative p hp

private lemma prime_at_root [IsAlgClosed k] (q : k[X]) (hq : q ≠ 0)
    (x : PrimeSpectrum k[X]) (hx : q ∈ x.asIdeal) :
    ∃ r ∈ q.roots, X - C r ∈ x.asIdeal := by
  have hprod : C q.leadingCoeff * (q.roots.map fun t ↦ X - C t).prod ∈ x.asIdeal := by
    rwa [← (IsAlgClosed.splits q).eq_prod_roots]
  have hu : IsUnit (C q.leadingCoeff) := (isUnit_iff_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr hq)).map C
  have hm := (x.isPrime.mem_or_mem hprod).resolve_left (x.isPrime.ne_top ∘
    fun h ↦ Ideal.eq_top_of_isUnit_mem _ h hu)
  obtain ⟨a, ha, hax⟩ := (x.isPrime.multiset_prod_mem_iff_exists_mem _).mp hm
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
  exact ⟨r, hr, hax⟩

-- `k[X] ⧸ (q)` is finite-dimensional, hence Artinian, so `V(q)` is finite.
private lemma finite_compl_basicOpen (q : k[X]) (hq : q ≠ 0) :
    (↑(PrimeSpectrum.basicOpen q) : Set (PrimeSpectrum k[X]))ᶜ.Finite := by
  have : Module.Finite k (AdjoinRoot q) := (AdjoinRoot.powerBasis hq).finite
  have : IsArtinianRing (AdjoinRoot q) := IsArtinianRing.of_finite k (AdjoinRoot q)
  refine (Set.finite_range (PrimeSpectrum.comap (AdjoinRoot.mk q))).subset ?_
  intro x hx
  have hqx : q ∈ x.asIdeal := by simpa [PrimeSpectrum.mem_basicOpen] using hx
  have hker : RingHom.ker (AdjoinRoot.mk q) ≤ x.asIdeal := fun a ha ↦
    x.asIdeal.mem_of_dvd (AdjoinRoot.mk_eq_zero.mp ha) hqx
  refine ⟨⟨x.asIdeal.map (AdjoinRoot.mk q),
    Ideal.map_isPrime_of_surjective AdjoinRoot.mk_surjective hker⟩, ?_⟩
  apply PrimeSpectrum.ext
  change Ideal.comap _ (Ideal.map _ _) = _
  rw [Ideal.comap_map_of_surjective' _ AdjoinRoot.mk_surjective, sup_eq_left.mpr hker]

private lemma avoids_critical_points [IsAlgClosed k] (p : k[X]) (hp : p.derivative ≠ 0)
    (x : PrimeSpectrum k[X])
    (hx : (Spec.map (CommRingCat.ofHom (aeval (R := k) p).toRingHom)) x ∈ PrimeSpectrum.basicOpen
      ((p.derivative.roots.map fun r ↦ X - C (p.eval r)).prod)) :
    x ∈ PrimeSpectrum.basicOpen p.derivative := by
  intro h
  obtain ⟨r, hr, hrx⟩ := prime_at_root p.derivative hp x h
  apply hx
  change (aeval (R := k) p).toRingHom ((p.derivative.roots.map fun r ↦ X - C (p.eval r)).prod) ∈
    x.asIdeal
  rw [map_multiset_prod, x.isPrime.multiset_prod_mem_iff_exists_mem]
  refine ⟨_, Multiset.mem_map.mpr ⟨_, Multiset.mem_map.mpr ⟨r, hr, rfl⟩, rfl⟩, ?_⟩
  apply x.asIdeal.mem_of_dvd _ hrx
  rw [dvd_iff_isRoot]
  change eval r (aeval p (X - C (p.eval r))) = 0
  simp

end Affine

/-- **Branch points of a polynomial map of the projective line.** Over an algebraically
closed field of characteristic zero, a nonconstant polynomial extends to a finite
endomorphism of the projective line, agreeing with polynomial evaluation on the affine
chart and fixing infinity. Its set-theoretic fibre over infinity is exactly infinity,
its source restriction to `D(p.derivative)` is étale, and it is unramified over the
complement of infinity and the values of `p` at the zeros of its derivative.

The affine coordinate is supplied as an open immersion over the field whose image is
the complement of the point `infinity`; in the standard chart this is `z = x/y` and
`infinity = [1 : 0]`. The affine compatibility equation uses the ring homomorphism
`w ↦ p(z)`. Unramifiedness is expressed as formal unramifiedness, since the finite
morphism is locally of finite type. The fibre assertion is about scheme points and
does not assert that the scheme-theoretic fibre is reduced.

Sources: The Stacks project, Definition 10.144.1 (Tag 00UB), Lemma 10.144.2 (Tag 00UC),
and Lemma 29.37.5 (Tag 02GK), <https://stacks.math.columbia.edu/tag/00UB>,
<https://stacks.math.columbia.edu/tag/00UC>, <https://stacks.math.columbia.edu/tag/02GK>;
B. Köck, *Belyi's theorem revisited*, Beitr. Algebra Geom. 45 (2004), 253–265,
proofs of Lemmas 3.5 and 3.6, p. 263, <https://www.emis.de/ft/11086>. -/
theorem polynomial_branch_points (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] (p : Polynomial k) (hp : 0 < p.natDegree)
    (j : Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))) ⟶
      projectiveSpace k 1) [IsOpenImmersion j.left]
    (infinity : (projectiveSpace k 1).left)
    (hchart : Set.range j.left = {infinity}ᶜ) :
    ∃ f : projectiveSpace k 1 ⟶ projectiveSpace k 1,
      IsFinite f.left ∧
      j.left ≫ f.left =
        Spec.map (CommRingCat.ofHom (Polynomial.aeval p).toRingHom) ≫ j.left ∧
      f.left infinity = infinity ∧
      f.left ⁻¹' {infinity} = {infinity} ∧
      Etale (Scheme.Opens.ι (X := Spec (CommRingCat.of (Polynomial k)))
        (PrimeSpectrum.basicOpen p.derivative) ≫ j.left ≫ f.left) ∧
      FormallyUnramified (f.left ∣_ branchValueComplement p j.left) := by
  let P := projectiveSpace k 1
  let A := Spec (CommRingCat.of (Polynomial k))
  let a : A ⟶ A := Spec.map (CommRingCat.ofHom (Polynomial.aeval p).toRingHom)
  have : IsIntegral P.left := line_integral k
  have : IsProper P.hom := ProjSpace.isProper_π k 1
  have hval (x : P.left) : ValuationRing (P.left.presheaf.stalk x) := by
    have : IsPrincipalIdealRing (P.left.presheaf.stalk x) := line_principal k x
    infer_instance
  have ha : (a ≫ j.left) ≫ P.hom = j.left ≫ P.hom := by
    rw [Category.assoc, Over.w j]
    change a ≫ Spec.map (CommRingCat.ofHom Polynomial.C) = Spec.map (CommRingCat.ofHom Polynomial.C)
    unfold a
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c ↦ Polynomial.aeval_C p c)
  obtain ⟨f, hπ, hf⟩ := extend (A := A) P.hom hval j.left (a ≫ j.left) ha
  have : IsProper (f ≫ P.hom) := hπ.symm ▸ ‹IsProper P.hom›
  have := IsProper.of_comp f P.hom
  have : QuasiSeparatedSpace P.left := quasiSeparatedSpace_of_quasiSeparated P.hom
  let D : A.Opens := PrimeSpectrum.basicOpen p.derivative
  have hder := Polynomial.derivative_ne_zero.mpr hp.ne'
  have : Nonempty D.toScheme := by
    refine ⟨⟨(⊥ : PrimeSpectrum (Polynomial k)), ?_⟩⟩
    exact hder
  have : IsAffine D.toScheme := IsAffineOpen.Spec_basicOpen (R := CommRingCat.of (Polynomial k)) _
  have he : Etale ((D.ι ≫ j.left) ≫ f) := by
    rw [Category.assoc, hf, ← Category.assoc]
    have : Etale (D.ι ≫ a) := affine_etale p
    infer_instance
  have hfin : (Set.range (D.ι ≫ j.left))ᶜ.Finite := by
    refine (((finite_compl_basicOpen p.derivative hder).image j.left).insert infinity).subset ?_
    intro x hx
    by_cases h : x = infinity
    · exact Or.inl h
    obtain ⟨z, rfl⟩ := (show x ∈ Set.range j.left by rw [hchart]; exact h)
    exact Or.inr ⟨z, fun hz ↦ hx ⟨⟨z, hz⟩, rfl⟩, rfl⟩
  obtain ⟨hfinite, hsurj⟩ := finite_surjective f (D.ι ≫ j.left) hfin
  -- The affine chart maps into itself, so only infinity can map to infinity.
  have hj (z : A) : j.left z ≠ infinity := by
    have h := Set.mem_range_self (f := j.left) z
    rwa [hchart] at h
  have hfa (z : A) : f (j.left z) = j.left (a z) := by
    rw [← Scheme.Hom.comp_apply, hf, Scheme.Hom.comp_apply]
  have honly (x : P.left) (hx : f x = infinity) : x = infinity := by
    by_contra h
    obtain ⟨z, rfl⟩ := (show x ∈ Set.range j.left by rw [hchart]; exact h)
    exact hj _ ((hfa z).symm.trans hx)
  obtain ⟨x, hx⟩ := f.surjective infinity
  have hfix : f infinity = infinity := (honly x hx) ▸ hx
  refine ⟨Over.homMk f hπ, hfinite, hf, hfix, ?_, ?_, ?_⟩
  · exact Set.ext fun z ↦ ⟨honly z, fun hz ↦ (congrArg f (Set.mem_singleton_iff.mp hz)).trans hfix⟩
  · rwa [Category.assoc] at he
  · apply unramified_restrict f (D.ι ≫ j.left)
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hx
    have h : x ≠ infinity := fun h ↦ hj y (hyx.trans ((congrArg f h).trans hfix))
    obtain ⟨z, rfl⟩ := (show x ∈ Set.range j.left by rw [hchart]; exact h)
    have hya : y = a z := j.left.isOpenEmbedding.injective (hyx.trans (hfa z))
    subst y
    exact ⟨⟨z, avoids_critical_points p hder z hy⟩, rfl⟩

end WantedExt.AlgebraicGeometry.PolynomialBranchPoints
