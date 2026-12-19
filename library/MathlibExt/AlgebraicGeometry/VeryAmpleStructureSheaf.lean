/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PolarisedAbelianScheme

/-!
# A connected reduced proper scheme with very ample structure sheaf is a point

Let `X` be a connected reduced scheme, proper over a field `k`. If its structure sheaf is very
ample over `k`, in the sense of `Scheme.Modules.ClosedImmersionBySections`, then `X` has at most
one point.

## Main results

* `subsingleton_of_veryAmple_structureSheaf`, in the namespace
  `WantedExt.AlgebraicGeometry.VeryAmpleStructureSheafWanted`: such a scheme is a subsingleton.
  It keeps the full name, statement and docstring of the wanted statement it proves.

## Implementation notes

The global sections of `X` are integral over `k` (`isIntegral_appTop_of_universallyClosed`), so
each of them is zero or a unit, as `X` is reduced and connected. On the preimage of the chart
`D₊(X i)`, the coordinate ratios pull back to quotients of the global sections that present the
structure sheaf, so every section of the affine chart pulls back to the restriction of a global
section. Hence the closed immersion is constant on the preimage of each chart, these preimages
are open sets with at most one point that cover `X`, and a connected space covered by such sets
has at most one point.

## References

* J. S. Milne, *Abelian Varieties*, version 2.00 (2008), Chapter I, proof of Theorem 7.2, p. 33,
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: remarks, without proof, that the structure
  sheaf of a connected variety is very ample only when the variety is a single point. The
  statement for a connected reduced proper scheme over a field, and its proof, are derived here.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

/-- A global section of a reduced connected scheme that is universally closed over a field is
zero or a unit. -/
private theorem eq_zero_or_isUnit_of_universallyClosed {K : Type u} [Field K] {X : Scheme.{u}}
    [IsReduced X] [ConnectedSpace X] (f : X ⟶ Spec (.of K)) [UniversallyClosed f]
    (s : Γ(X, ⊤)) : s = 0 ∨ IsUnit s := by
  have hB : IsField Γ(Spec (.of K), ⊤) :=
    (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField K)
  obtain ⟨p, hpm, hp⟩ := isIntegral_appTop_of_universallyClosed f s
  let φ := f.appTop.hom
  have hnt : Nontrivial Γ(Spec (.of K), ⊤) := by
    let := hB.toField
    infer_instance
  have hp0 : p ≠ 0 := hpm.ne_zero
  obtain ⟨q, hq⟩ : Polynomial.X ^ p.natTrailingDegree ∣ p :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hq0 : q.coeff 0 ≠ 0 := by
    have h := Polynomial.coeff_X_pow_mul q p.natTrailingDegree 0
    rw [zero_add, ← hq] at h
    rw [← h]
    exact mt Polynomial.trailingCoeff_eq_zero.1 hp0
  set t := Polynomial.eval₂ φ s q with ht
  have hst : s ^ p.natTrailingDegree * t = 0 := by
    rw [ht, ← Polynomial.eval₂_X_pow (f := φ), ← Polynomial.eval₂_mul, ← hq]
    exact hp
  have hcu : IsUnit (φ (q.coeff 0)) := by
    let := hB.toField
    exact (isUnit_iff_ne_zero.2 hq0).map φ
  have htdecomp : t = φ (q.coeff 0) + s * Polynomial.eval₂ φ s q.divX := by
    conv_lhs => rw [ht, ← Polynomial.divX_mul_X_add q]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
    ring
  have hdisj : ∀ x : X, x ∈ X.basicOpen s → x ∉ X.basicOpen t := by
    intro x hxs hxt
    rw [Scheme.mem_basicOpen _ _ _ (Set.mem_univ x)] at hxs hxt
    have h0 := congrArg (X.presheaf.germ ⊤ x (Set.mem_univ x)).hom hst
    rw [map_mul, map_pow, map_zero] at h0
    exact not_isUnit_zero (h0 ▸ (hxs.pow _).mul hxt)
  have hcov : ∀ x : X, x ∈ X.basicOpen s ∨ x ∈ X.basicOpen t := by
    intro x
    by_cases hxs : x ∈ X.basicOpen s
    · exact Or.inl hxs
    · right
      rw [Scheme.mem_basicOpen _ _ _ (Set.mem_univ x)] at hxs ⊢
      have hm : (X.presheaf.germ ⊤ x (Set.mem_univ x)).hom s ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
        (IsLocalRing.mem_maximalIdeal _).2 hxs
      have hcu' := hcu.map (X.presheaf.germ ⊤ x (Set.mem_univ x)).hom
      rw [htdecomp, map_add, map_mul]
      by_contra hne
      have hmem := sub_mem ((IsLocalRing.mem_maximalIdeal _).2 hne)
        ((IsLocalRing.maximalIdeal _).mul_mem_right
          ((X.presheaf.germ ⊤ x (Set.mem_univ x)).hom (Polynomial.eval₂ φ s q.divX)) hm)
      rw [add_sub_cancel_right] at hmem
      exact (IsLocalRing.mem_maximalIdeal _).1 hmem hcu'
  have hclopen : IsClopen (X.basicOpen s : Set X) := by
    refine ⟨?_, (X.basicOpen s).isOpen⟩
    have : (X.basicOpen s : Set X)ᶜ = X.basicOpen t := by
      ext x
      simp only [Set.mem_compl_iff, SetLike.mem_coe]
      exact ⟨fun h => (hcov x).resolve_left h, fun h hs => hdisj x hs h⟩
    rw [← isOpen_compl_iff, this]
    exact (X.basicOpen t).isOpen
  rcases isClopen_iff.1 hclopen with h | h
  · left
    rw [← basicOpen_eq_bot_iff]
    exact SetLike.coe_injective h
  · right
    have htop : X.basicOpen s = ⊤ := SetLike.coe_injective h
    have hu : IsUnit ((X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom s) :=
      X.toRingedSpace.isUnit_res_basicOpen s
    have hle : (⊤ : X.Opens) ≤ X.basicOpen s := htop.ge
    have e : (homOfLE (X.basicOpen_le s)).op ≫ (homOfLE hle).op =
        𝟙 (Opposite.op (⊤ : X.Opens)) := Subsingleton.elim _ _
    convert hu.map (X.presheaf.map (homOfLE hle).op).hom
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, e, CategoryTheory.Functor.map_id,
      ConcreteCategory.id_apply]

/-- Two points of an affine open subset `W` of a scheme coincide when they lie in the same basic
opens of the sections over `W`. -/
private theorem eq_of_forall_mem_basicOpen_iff {Y : Scheme.{u}} {W : Y.Opens}
    (hW : IsAffineOpen W) {p q : Y} (hp : p ∈ W) (hq : q ∈ W)
    (h : ∀ g : Γ(Y, W), p ∈ Y.basicOpen g ↔ q ∈ Y.basicOpen g) : p = q := by
  have key : ∀ a b : Y, a ∈ W → (∀ g : Γ(Y, W), a ∈ Y.basicOpen g ↔ b ∈ Y.basicOpen g) →
      ∀ s : Set Y, IsOpen s → a ∈ s → b ∈ s := by
    intro a b ha hab s hs has
    obtain ⟨g, hg, hag⟩ := hW.exists_basicOpen_le (V := ⟨s, hs⟩) ⟨a, has⟩ ha
    exact hg ((hab g).1 hag)
  refine Inseparable.eq (inseparable_iff_forall_isOpen.2 fun s hs => ?_)
  exact ⟨key p q hp h s hs, key q p hq (fun g => (h g).symm) s hs⟩

/-- A connected space covered by open sets with at most one point each has at most one
point. -/
private theorem subsingleton_of_forall_subsingleton {T : Type*} [TopologicalSpace T]
    [ConnectedSpace T] {ι : Type*} (U : ι → Set T) (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i) (hsub : ∀ i, (U i).Subsingleton) : Subsingleton T := by
  have hopen : ∀ x : T, IsOpen ({x} : Set T) := by
    intro x
    obtain ⟨i, hi⟩ := hcov x
    rw [← (hsub i).eq_singleton_of_mem hi]
    exact hU i
  have : DiscreteTopology T := discreteTopology_iff_isOpen_singleton.2 hopen
  refine ⟨fun x y => ?_⟩
  have h := (isClopen_discrete ({x} : Set T)).eq_univ (Set.singleton_nonempty x)
  have hy : y ∈ ({x} : Set T) := h ▸ Set.mem_univ y
  exact (Set.mem_singleton_iff.1 hy).symm

/-- On the chart `D₊(X i)` of projective space over `R`, the section that a scalar `r` of `R`
defines is the restriction of the pullback of `r` along the structure morphism. -/
private theorem awayToSection_algebraMap (R : Type u) [CommRing R] (N : ℕ) (i : Fin (N + 1))
    (r : R) :
    (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
        (MvPolynomial.X i)).hom (algebraMap R _ r) =
      ((Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)).presheaf.map
          (homOfLE le_top).op).hom
        ((ProjSpace.π R N).appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r)) := by
  have h := congrArg Scheme.Hom.appTop (ProjSpace.awayι_comp_π R N i)
  simp only [Scheme.Hom.comp_appTop, Proj.awayι] at h
  set e := Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
    (MvPolynomial.X i) (X_mem_one R N i) one_pos
  have he : e.inv.appTop ≫ e.hom.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
    rfl
  have h2 : (π R N).appTop ≫ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      (MvPolynomial.X i)).ι.appTop =
      (Spec.map (CommRingCat.ofHom (algebraMap R _))).appTop ≫ e.hom.appTop := by
    rw [← h, Category.assoc, Category.assoc, he, Category.comp_id]
  have h3 : e.hom.appTop = (Scheme.ΓSpecIso _).hom ≫
      Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i) ≫
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
        (MvPolynomial.X i)).topIso.inv := by
    rw [Proj.basicOpenIsoSpec_hom]
    exact Proj.basicOpenToSpec_app_top _ (MvPolynomial.X i)
  rw [h3, ← Category.assoc, Scheme.ΓSpecIso_naturality, Category.assoc] at h2
  have h4 := congrArg (fun g => ((Proj.basicOpen
    (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i)).topIso.hom).hom
    (g.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r))) h2
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at h4
  convert h4.symm using 1
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
  conv_rhs => erw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact congrArg (fun g => ((Proj _).presheaf.map g).hom _) (Subsingleton.elim _ _)

/-- Under the hypotheses of `subsingleton_of_veryAmple_structureSheaf`, the preimage of each
chart `D₊(X i)` under a presentation of the structure sheaf by global sections, whose morphism to
projective space is injective, has at most one point. -/
private theorem subsingleton_preimage_basicOpen {K : Type u} [Field K] {X : Scheme.{u}}
    [IsReduced X] [ConnectedSpace X] (f : X ⟶ Spec (.of K)) [UniversallyClosed f] {N : ℕ}
    (P : Scheme.Modules.ProjPresentation (SheafOfModules.unit X.ringCatSheaf) f N)
    (hinj : Function.Injective P.toProj) (i : Fin (N + 1)) :
    (P.toProj ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
      (MvPolynomial.X i) : Set X).Subsingleton := by
  have hdich := eq_zero_or_isUnit_of_universallyClosed f
  set W := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
    (MvPolynomial.X i) with hW
  set U := P.toProj ⁻¹ᵁ W with hU
  let res : Γ(X, ⊤) →+* Γ(X, U) := (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
  let Ψ : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
      (MvPolynomial.X i) →+* Γ(X, U) :=
    (P.toProj.app W).hom.comp (Proj.awayToSection _ (MvPolynomial.X i)).hom
  have hratio : ∀ j, Ψ (ratio K N i j) ∈ res.range := by
    intro j
    have h := P.app_ratio_smul i j
    change Ψ (ratio K N i j) * res (P.σ i) = res (P.σ j) at h
    rcases hdich (P.σ i) with h0 | hu
    · have hfr := (P.frame i U le_rfl).1
      have hsub : Subsingleton Γ(X, U) := by
        refine ⟨fun a b => hfr ?_⟩
        change a * res (P.σ i) = b * res (P.σ i)
        rw [h0, map_zero, mul_zero, mul_zero]
      exact ⟨0, Subsingleton.elim _ _⟩
    · obtain ⟨u, hu⟩ := hu
      refine ⟨(show Γ(X, ⊤) from P.σ j) * ↑u⁻¹, ?_⟩
      rw [map_mul, ← h, ← hu, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  have halg : ∀ r : K, Ψ (algebraMap K _ r) ∈ res.range := by
    intro r
    refine ⟨P.toProj.appTop.hom ((ProjSpace.π K N).appTop.hom
      ((Scheme.ΓSpecIso (.of K)).inv.hom r)), ?_⟩
    change _ = (P.toProj.app W).hom ((Proj.awayToSection _ (MvPolynomial.X i)).hom _)
    rw [awayToSection_algebraMap K N i r]
    have := congrArg (fun g => g.hom ((ProjSpace.π K N).appTop.hom
      ((Scheme.ΓSpecIso (.of K)).inv.hom r))) (P.toProj.naturality (homOfLE (le_top : W ≤ ⊤)).op)
    simp only [CommRingCat.comp_apply] at this
    rw [this]
    rfl
  have hall : ∀ a, Ψ a ∈ res.range := by
    let S : Subalgebra K (HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) (MvPolynomial.X i)) :=
      { (res.range.comap Ψ) with
        algebraMap_mem' := halg }
    have hS : Algebra.adjoin K (Set.range (ratio K N i)) ≤ S :=
      Algebra.adjoin_le (Set.range_subset_iff.2 hratio)
    intro a
    exact hS (by rw [adjoin_range_ratio]; trivial)
  intro x hx y hy
  apply hinj
  refine eq_of_forall_mem_basicOpen_iff
    (Proj.isAffineOpen_basicOpen _ (MvPolynomial.X i) (X_mem_one K N i) one_pos) hx hy
    fun g => ?_
  obtain ⟨a, rfl⟩ : ∃ a, (Proj.awayToSection _ (MvPolynomial.X i)).hom a = g :=
    ⟨(Proj.basicOpenIsoAway _ (MvPolynomial.X i) (X_mem_one K N i) one_pos).inv.hom g,
      by rw [← Proj.basicOpenIsoAway_hom (f_deg := X_mem_one K N i) (hm := one_pos),
        Iso.inv_hom_id_apply]⟩
  obtain ⟨ℓ, hℓ⟩ := hall a
  have hpre : ∀ z : X, z ∈ U →
      (P.toProj z ∈ (Proj _).basicOpen ((Proj.awayToSection _ (MvPolynomial.X i)).hom a) ↔
        z ∈ X.basicOpen ℓ) := by
    intro z hz
    rw [← Scheme.Hom.mem_preimage, Scheme.Hom.preimage_basicOpen]
    change z ∈ X.basicOpen (Ψ a) ↔ _
    rw [← hℓ, Scheme.basicOpen_res]
    exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
  rw [hpre x hx, hpre y hy]
  rcases hdich ℓ with h0 | hu
  · rw [h0, Scheme.basicOpen_zero]
    exact ⟨fun h => h.elim, fun h => h.elim⟩
  · rw [Scheme.basicOpen_of_isUnit _ hu]
    exact ⟨fun _ => trivial, fun _ => trivial⟩

end AlgebraicGeometry

namespace WantedExt.AlgebraicGeometry.VeryAmpleStructureSheafWanted

/-- **Points of a connected proper scheme with very ample structure sheaf.** A connected reduced
proper scheme over a field whose structure sheaf is very ample consists of a single point. In
particular, this applies to a connected complete variety. Milne states the connected complete
variety case in the proof of I.7.2; the cited passage does not prove the general reduced-scheme
formulation. Completeness is expressed by properness of
the structure morphism, and very ampleness by a closed immersion defined by global sections of the
structure sheaf.

Source: J. S. Milne, *Abelian Varieties*, version 2.00 (2008), Chapter I, proof of
Theorem 7.2, p. 33, <https://www.jmilne.org/math/CourseNotes/AV.pdf>. -/
theorem subsingleton_of_veryAmple_structureSheaf
    (k : Type u) [Field k] (X : Scheme.{u}) [IsReduced X] [ConnectedSpace X]
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (hveryAmple : Scheme.Modules.ClosedImmersionBySections
      (SheafOfModules.unit X.ringCatSheaf) f) : Subsingleton X := by
  obtain ⟨N, P, hP⟩ := hveryAmple
  have hinj : Function.Injective P.toProj := P.toProj.isEmbedding.injective
  refine subsingleton_of_forall_subsingleton
    (fun i : Fin (N + 1) => (P.toProj ⁻¹ᵁ Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i) : Set X))
    (fun i => (P.toProj ⁻¹ᵁ _).isOpen) (fun x => ?_)
    (subsingleton_preimage_basicOpen f P hinj)
  obtain ⟨j, z, hz⟩ := (ProjSpace.affineOpenCover k N).openCover.exists_eq (P.toProj x)
  let j' : Fin (N + 1) := j
  refine ⟨j', ?_⟩
  change P.toProj x ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)
    (MvPolynomial.X j')
  rw [← hz, ProjSpace.affineOpenCover_f k N j',
    ← Proj.opensRange_awayι (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)
      (MvPolynomial.X j') (X_mem_one k N j') one_pos]
  exact ⟨z, rfl⟩

end WantedExt.AlgebraicGeometry.VeryAmpleStructureSheafWanted
