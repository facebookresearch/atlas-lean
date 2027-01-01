/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ContinuousAdicCoefficients

import Mathlib.RingTheory.Localization.BaseChange

@[expose] public noncomputable section

/-!
# Scalar extension of continuous maps to an open lattice

This module proves
`WantedExt.AlgebraicGeometry.ContinuousAdicCoefficients.latticeScalarComparison_isIso`.

Authors: Bhargav Bhatt, Peter Scholze.

Source: The pro-étale topology for schemes, Lemma 4.2.12 and
Lemma 6.8.2, https://arxiv.org/abs/1309.1198.
The same argument applies to an open lattice in a topological module.

For example, with `R = ℤ_ℓ`, `S = ℚ_ℓ` and `L = ℤ_ℓⁿ ⊆ V = ℚ_ℓⁿ`, the sheafified extension of
scalars of `C(-, ℤ_ℓⁿ)` is `C(-, ℚ_ℓⁿ)`.

Proof sketch: on an object with quasi-compact underlying space, one common denominator `a ^ n`
moves every value of a continuous map into `L`, so the presheaf comparison is bijective there;
affine open covers reduce every object to such objects, so the comparison is locally bijective
and its sheafification is an isomorphism.
-/

namespace WantedExt.AlgebraicGeometry.ContinuousAdicCoefficients

open CategoryTheory _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.ContinuousAdicCoefficients
open CategoryTheory.Functor CategoryTheory.Limits Opposite _root_.AlgebraicGeometry.Scheme
open scoped ChangeOfRings

universe u

section Helpers

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable {a : R}

private lemma bijective_of_denominators [IsLocalization.Away a S]
    {M : ModuleCat.{u + 1} R} {N : ModuleCat.{u + 1} S}
    (j : M ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj N)
    (g : (ModuleCat.extendScalars (algebraMap R S)).obj M ⟶ N)
    (hg : ∀ m : M, g ((1 : S) ⊗ₜ[R, algebraMap R S] m) = j m)
    (hj : Function.Injective j)
    (hclear : ∀ y : N, ∃ (n : ℕ) (m : M), (algebraMap R S a) ^ n • y = j m) :
    Function.Bijective g := by
  have hloc : IsLocalization (Submonoid.powers a) S := ‹IsLocalization.Away a S›
  let : Algebra R S := (algebraMap R S).toAlgebra
  let : IsLocalization (Submonoid.powers a) S := ⟨hloc.toIsLocalizationMap⟩
  let : Module R N := Module.compHom N (algebraMap R S)
  let : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let j' : M →ₗ[R] N := j.hom
  let : IsLocalizedModule (Submonoid.powers a) j' := by
    constructor
    · intro s
      rw [← (Algebra.lsmul R (A := S) R N).commutes]
      exact (IsLocalization.map_units S s).map (Algebra.lsmul R (A := S) R N).toRingHom
    · intro y
      obtain ⟨n, m, hm⟩ := hclear y
      refine ⟨(m, ⟨a ^ n, n, rfl⟩), ?_⟩
      change algebraMap R S (a ^ n) • y = j m
      rwa [map_pow]
    · intro _ _ h
      exact ⟨1, congrArg (fun m : M ↦ (1 : Submonoid.powers a) • m) (hj h)⟩
  let e := (IsLocalizedModule.isBaseChange (Submonoid.powers a) S j').equiv
  have he : g = ModuleCat.ofHom e.toLinearMap := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    exact (hg m).trans (by
      change j m = e ((1 : S) ⊗ₜ[R, algebraMap R S] m)
      rw [IsBaseChange.equiv_tmul, one_smul]
      rfl)
  rw [he]
  exact e.bijective

variable {V : Type (u + 1)} [TopologicalSpace V] [AddCommGroup V] [Module S V]
  [ContinuousConstSMul S V]
variable (L : Submodule R (restrictedVector R S V))

private lemma common_denominator {T : Type u} [TopologicalSpace T] [CompactSpace T]
    (hopen : IsOpen (L : Set (restrictedVector R S V)))
    (hfull : ∀ v : V, ∃ n : ℕ, (algebraMap R S a) ^ n • v ∈ L) (f : C(T, V)) :
    ∃ n : ℕ, ∀ t : T, (algebraMap R S a) ^ n • f t ∈ L := by
  let U (n : ℕ) : Set T := {t | (algebraMap R S a) ^ n • f t ∈ L}
  have hopenU (n : ℕ) : IsOpen (U n) :=
    hopen.preimage (f.continuous.const_smul _)
  have hcover : (Set.univ : Set T) ⊆ ⋃ n, U n := fun t _ ↦
    Set.mem_iUnion.mpr (hfull (f t))
  have hmono : Monotone U := by
    intro m n hmn t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    change (algebraMap R S a) ^ (m + k) • f t ∈ L
    rw [add_comm m, pow_add, mul_smul, ← map_pow]
    exact L.smul_mem (a ^ k) ht
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover U hopenU hcover hmono.directed_le
  exact ⟨n, fun t ↦ hn (Set.mem_univ t)⟩

private lemma covering_of_compact_domains {X : Scheme.{u}} (U : X.ProEt)
    (B : Sieve U) (hB : ∀ ⦃W : X.ProEt⦄ (g : W ⟶ U), CompactSpace W.left → B g) :
    B ∈ ProEt.topology X U := by
  let cover := U.left.affineOpenCover
  let W (i : cover.I₀) : X.ProEt := ProEt.mk (cover.f i ≫ U.hom)
  let f (i : cover.I₀) : W i ⟶ U := MorphismProperty.Over.homMk (cover.f i) rfl
  have hcover : Sieve.ofArrows W f ∈ ProEt.topology X U := by
    apply Precoverage.generate_mem_toGrothendieck
    rw [ProEt.precoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows]
    exact etalePrecoverage_le_proetalePrecoverage _
      (precoverage_mono (P := @IsOpenImmersion) (Q := @Etale) (fun _ _ _ _ ↦ inferInstance)
        _ cover.openCover.mem₀)
  refine (ProEt.topology X).superset_covering ?_ hcover
  rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro i
  exact hB (f i) (inferInstanceAs (CompactSpace (Spec (cover.X i))))

end Helpers

/-- **Scalar extension of continuous maps to an open lattice.** Let $R$ be a commutative ring,
$a \in R$, $S$ a localization of $R$ away from $a$, $V$ a topological abelian group with an
$S$-module structure in which multiplication by each scalar is continuous, and $L$ an open,
finitely generated $R$-submodule of $V$ such that every $v \in V$ has a multiple $a^n v$ in $L$.
Then for every scheme $X$, the comparison from the sheafified extension of scalars to $S$ of the
sheaf $C(-, L)$ to the sheaf $C(-, V)$ on the small pro-étale site of $X$ is an isomorphism. -/
public theorem latticeScalarComparison_isIso
    (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (a : R) [IsLocalization.Away a S]
    (V : Type (u + 1)) [TopologicalSpace V] [AddCommGroup V] [Module S V]
    [IsTopologicalAddGroup V] [ContinuousConstSMul S V]
    (L : Submodule R (restrictedVector R S V)) [Module.Finite R L]
    (openLattice : IsOpen (L : Set (restrictedVector R S V)))
    (fullLattice : ∀ v : V, ∃ n : ℕ, (algebraMap R S a) ^ n • v ∈ L)
    (X : Scheme.{u}) :
    IsIso (latticeScalarComparison R S V L X) := by
  let J := ProEt.topology X
  let E := ModuleCat.extendScalars.{0, 0, u + 1} (algebraMap R S)
  let P := (continuousModuleSheaf R L X).obj ⋙ E
  let Q := (continuousModuleSheaf S V X).obj
  let c := latticeScalarComparison R S V L X
  let η : P ⟶ Q := toSheafify J P ≫ c.hom
  have hη (U : X.ProEtᵒᵖ) (m : (continuousModuleSheaf R L X).obj.obj U) :
      η.app U ((1 : S) ⊗ₜ[R, algebraMap R S] m) =
        (latticeInclusionSheaf R S V L X).hom.app U m := by
    let adj := Sheaf.adjunction J
      (ModuleCat.extendRestrictScalarsAdj.{u + 1, 0, 0} (algebraMap R S))
    have h := (adj.homEquiv _ _).apply_symm_apply (latticeInclusionSheaf R S V L X)
    change (adj.homEquiv _ _) c = _ at h
    rw [Adjunction.homEquiv_unit] at h
    have hh := congrArg (fun k ↦ k.hom.app U m) h
    simp only [adj, ObjectProperty.FullSubcategory.comp_hom, Sheaf.adjunction_unit_app_hom,
      NatTrans.comp_app, ConcreteCategory.comp_apply, Adjunction.whiskerRight_unit_app_app] at hh
    change c.hom.app U ((toSheafify J P).app U ((1 : S) ⊗ₜ[R, algebraMap R S] m)) = _ at hh
    change c.hom.app U ((toSheafify J P).app U ((1 : S) ⊗ₜ[R, algebraMap R S] m)) = _
    exact hh
  have hbij (U : X.ProEt) (hU : CompactSpace U.left) :
      Function.Bijective (η.app (op U)) := by
    let := hU
    let j := (latticeInclusionSheaf R S V L X).hom.app (op U)
    apply bijective_of_denominators (a := a) j _ (hη (op U))
    · intro f g hfg
      apply ContinuousMap.ext
      intro x
      exact Subtype.ext (congrArg (fun t : C(U.left, V) ↦ t x) hfg)
    · intro f
      change C(U.left, V) at f
      obtain ⟨n, hn⟩ := common_denominator L openLattice fullLattice f
      let m : C(U.left, L) :=
        ⟨fun x ↦ ⟨(algebraMap R S a) ^ n • f x, hn x⟩,
          (f.continuous.const_smul _).subtype_mk _⟩
      exact ⟨n, m, ContinuousMap.ext fun _ ↦ rfl⟩
  have hi : Presheaf.IsLocallyInjective J η := by
    constructor
    intro U x y h
    apply covering_of_compact_domains
    intro W g hW
    change P.map g.op x = P.map g.op y
    apply (hbij W hW).injective
    simpa only [← NatTrans.naturality_apply] using congrArg (Q.map g.op) h
  have hs : Presheaf.IsLocallySurjective J η := by
    constructor
    intro U s
    apply covering_of_compact_domains
    intro W g hW
    exact (hbij W hW).surjective (Q.map g.op s)
  let : HasLimits (ModuleCat.{u + 1} S) :=
    ModuleCat.hasLimitsOfSize.{u + 1, u + 1, u + 1, 0}
  let : PreservesColimitsOfSize.{u + 1, u + 1}
      (forget₂ (ModuleCat.{u + 1} S) AddCommGrpCat.{u + 1}) :=
    ModuleCat.forget₂PreservesColimitsOfSize.{u + 1, 0, u + 1, u + 1} S
  let : PreservesFilteredColimits (forget (ModuleCat.{u + 1} S)) :=
    comp_preservesFilteredColimits.{u + 1, u + 1}
      (forget₂ (ModuleCat.{u + 1} S) AddCommGrpCat.{u + 1}) (forget AddCommGrpCat.{u + 1})
  apply (Sheaf.isLocallyBijective_iff_isIso c).mp
  exact ⟨(Presheaf.comp_isLocallyInjective_iff J (toSheafify J P) c.hom).mp hi,
    (Presheaf.comp_isLocallySurjective_iff J (toSheafify J P) c.hom).mp hs⟩

end WantedExt.AlgebraicGeometry.ContinuousAdicCoefficients
