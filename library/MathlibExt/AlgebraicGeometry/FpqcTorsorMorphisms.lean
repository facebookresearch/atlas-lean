/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.WittDiscTorsorModels
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.RingHom.Flat

/-!
# Maps of fpqc torsors over an affine base

Let `G` be an affine group scheme over a commutative ring `E`, and let `A` be an `E`-algebra.

* `affineTest`: the object `Spec R → Spec A` of the fpqc site of `Spec A`, for a ring map `A → R`.
* `hom_ext_of_injective_tests`: two equivariant maps between fpqc `G`-torsors over `Spec A` are
  equal if they agree at one section over each member of a family of affine tests `Spec C → Spec A`
  whose ring maps `A → C` have no common nonzero element in their kernels. No flatness or covering
  condition is imposed on the family.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.FpqcTorsorMorphisms

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme
open MathlibExt.CategoryTheory.SheafTorsorGroupoids
open WittDiscTorsorModels TensorProduct

/-! ### Sections of actions -/

section Actions

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Sheaf J GrpCat.{w}}
  {X Y : Action J G} {T U : Cᵒᵖ}

private def act (X : Action J G) (x : X.sheaf.obj.obj T) (g : (groupSets J G).obj.obj T) :
    X.sheaf.obj.obj T := X.action.app T (x, g)

private def ev (a : X ⟶ Y) (x : X.sheaf.obj.obj T) : Y.sheaf.obj.obj T := a.val.hom.app T x

private def res (X : Action J G) (f : T ⟶ U) (x : X.sheaf.obj.obj T) : X.sheaf.obj.obj U :=
  X.sheaf.obj.map f x

private theorem act_one (x : X.sheaf.obj.obj T) : act X x 1 = x := X.unit T x

private theorem ev_act (a : X ⟶ Y) (x : X.sheaf.obj.obj T) (g : (groupSets J G).obj.obj T) :
    ev a (act X x g) = act Y (ev a x) g := a.property T x g

private theorem ev_res (a : X ⟶ Y) (f : T ⟶ U) (x : X.sheaf.obj.obj T) :
    ev a (res X f x) = res Y f (ev a x) :=
  congrArg (fun k ↦ k x) (a.val.hom.naturality f)

private theorem res_act (f : T ⟶ U) (x : X.sheaf.obj.obj T) (g : (groupSets J G).obj.obj T) :
    res X f (act X x g) = act X (res X f x) ((groupSets J G).obj.map f g) :=
  (congrArg (fun k ↦ k (x, g)) (X.action.naturality f)).symm

private theorem actionPair_bijective (h : IsIso (actionPair J G X)) (T : Cᵒᵖ) :
    Function.Bijective fun x : X.sheaf.obj.obj T × (groupSets J G).obj.obj T ↦
      (x.1, act X x.1 x.2) :=
  ConcreteCategory.bijective_of_isIso ((actionPair J G X).app T)

private theorem exists_act_eq (h : IsIso (actionPair J G X)) (x y : X.sheaf.obj.obj T) :
    ∃ g, act X x g = y := by
  obtain ⟨⟨x', g⟩, hg⟩ := (actionPair_bijective h T).2 (x, y)
  obtain ⟨rfl, hy⟩ := Prod.ext_iff.1 hg
  exact ⟨g, hy⟩

private theorem act_injective (h : IsIso (actionPair J G X)) {x : X.sheaf.obj.obj T}
    {g g' : (groupSets J G).obj.obj T} (hg : act X x g = act X x g') : g = g' := by
  have he : (x, g) = (x, g') := (actionPair_bijective h T).1 (Prod.ext rfl hg)
  exact (Prod.ext_iff.1 he).2

-- Equivariant maps that agree at one section agree on all sections over every refinement.
private theorem ev_eq_of_eq (h : IsIso (actionPair J G X)) (a b : X ⟶ Y) (f : T ⟶ U)
    {x : X.sheaf.obj.obj T} (hx : ev a x = ev b x) (y : X.sheaf.obj.obj U) : ev a y = ev b y := by
  obtain ⟨g, rfl⟩ := exists_act_eq h (res X f x) y
  rw [ev_act, ev_act, ev_res, ev_res, hx]

end Actions

/-! ### Affine tests and their group points -/

section Points

variable {E : Type} [CommRing E] (G : Over (Spec (.of E))) [GrpObj G]
  {A R R' : CommRingCat.{0}} (α : CommRingCat.of E ⟶ A)

/-- The affine test `Spec R → Spec A` of the fpqc site of `Spec A`: for a commutative ring `E`, an
`E`-algebra `A` with structure map `α` and a ring map `φ : A → R`, the scheme `Spec R` over
`Spec E` through `α` and `φ`, with its map `Spec φ` to `Spec A`. -/
abbrev affineTest (φ : A ⟶ R) : Site E (Over.mk (Spec.map α)) :=
  Over.mk (Over.homMk (Spec.map φ) rfl : Over.mk (Spec.map φ ≫ Spec.map α) ⟶ Over.mk (Spec.map α))

private abbrev Points (φ : A ⟶ R) :=
  (groupSets (topology E (Over.mk (Spec.map α))) (groupSheaf E G _)).obj.obj (op (affineTest α φ))

private abbrev Sections (N : Action (topology E (Over.mk (Spec.map α))) (groupSheaf E G _))
    (φ : A ⟶ R) := N.sheaf.obj.obj (op (affineTest α φ))

private def testMap {φ : A ⟶ R} {φ' : A ⟶ R'} (ψ : R ⟶ R') (h : φ ≫ ψ = φ') :
    affineTest α φ' ⟶ affineTest α φ :=
  Over.homMk (Over.homMk (Spec.map ψ) (by
    change Spec.map ψ ≫ Spec.map φ ≫ Spec.map α = Spec.map φ' ≫ Spec.map α
    rw [← Category.assoc, ← Spec.map_comp, h])) (by
    apply Over.OverMorphism.ext
    change Spec.map ψ ≫ Spec.map φ = Spec.map φ'
    rw [← Spec.map_comp, h])

variable {G α}

private abbrev resPoint {φ : A ⟶ R} {φ' : A ⟶ R'} (ψ : R ⟶ R') (h : φ ≫ ψ = φ')
    (g : Points G α φ) : Points G α φ' :=
  (groupSets (topology E (Over.mk (Spec.map α))) (groupSheaf E G _)).obj.map (testMap α ψ h).op g

private def toHom {φ : A ⟶ R} (g : Points G α φ) : Over.mk (Spec.map φ ≫ Spec.map α) ⟶ G :=
  ULift.down (α := Over.mk (Spec.map φ ≫ Spec.map α) ⟶ G) g

private theorem resPoint_one {φ : A ⟶ R} {φ' : A ⟶ R'} (ψ : R ⟶ R') (h : φ ≫ ψ = φ') :
    resPoint ψ h (1 : Points G α φ) = 1 :=
  map_one ((groupSheaf E G _).obj.map (testMap α ψ h).op).hom

-- The ring map of a group point over an affine test.
private def coord [IsAffine G.left] {φ : A ⟶ R} (g : Points G α φ) : Γ(G.left, ⊤) ⟶ R :=
  Spec.preimage ((toHom g).left ≫ G.left.isoSpec.hom)

private theorem coord_resPoint [IsAffine G.left] {φ : A ⟶ R} {φ' : A ⟶ R'} (ψ : R ⟶ R')
    (h : φ ≫ ψ = φ') (g : Points G α φ) : coord (resPoint ψ h g) = coord g ≫ ψ := by
  apply Spec.map_injective
  rw [Spec.map_comp, coord, coord, Spec.map_preimage, Spec.map_preimage, ← Category.assoc]
  rfl

private theorem coord_injective [IsAffine G.left] {φ : A ⟶ R} :
    Function.Injective (coord : Points G α φ → _) := by
  intro g g' h
  apply ULift.down_injective (α := Over.mk (Spec.map φ ≫ Spec.map α) ⟶ G)
  apply Over.OverMorphism.ext
  rw [← cancel_mono G.left.isoSpec.hom]
  exact Spec.preimage_injective h

-- The ideal of the closed subscheme where a group point is trivial.
private def trivialIdeal [IsAffine G.left] {φ : A ⟶ R} (g : Points G α φ) : Ideal R :=
  Ideal.span (Set.range fun o ↦ coord g o - coord (1 : Points G α φ) o)

private theorem resPoint_eq_one_iff [IsAffine G.left] {φ : A ⟶ R} {φ' : A ⟶ R'} (ψ : R ⟶ R')
    (h : φ ≫ ψ = φ') (g : Points G α φ) :
    resPoint ψ h g = 1 ↔ ∀ x ∈ trivialIdeal g, ψ x = 0 := by
  have hker : resPoint ψ h g = 1 ↔ trivialIdeal g ≤ RingHom.ker ψ.hom := by
    rw [← coord_injective.eq_iff, ← resPoint_one ψ h, coord_resPoint, coord_resPoint, trivialIdeal,
      Ideal.span_le, Set.range_subset_iff, CommRingCat.hom_ext_iff, RingHom.ext_iff]
    refine forall_congr' fun o ↦ ?_
    change ψ (coord g o) = ψ (coord (1 : Points G α φ) o) ↔
      ψ (coord g o - coord (1 : Points G α φ) o) = 0
    rw [map_sub, sub_eq_zero]
  exact hker

private theorem eq_one_of_trivialIdeal_eq_bot [IsAffine G.left] {φ : A ⟶ R} (g : Points G α φ)
    (h : trivialIdeal g = ⊥) : g = 1 := by
  apply coord_injective
  ext o
  have : coord g o - coord (1 : Points G α φ) o ∈ trivialIdeal g := Ideal.subset_span ⟨o, rfl⟩
  rw [h] at this
  exact sub_eq_zero.1 this

-- Two equivariant maps agree at a restricted section exactly where their difference is trivial.
private theorem ev_res_eq_iff
    {N N' : Action (topology E (Over.mk (Spec.map α))) (groupSheaf E G _)}
    (hN' : IsIso (actionPair _ _ N')) (a b : N ⟶ N') {φ : A ⟶ R} {φ' : A ⟶ R'} (ψ : R ⟶ R')
    (h : φ ≫ ψ = φ') {x : Sections G α N φ} {g : Points G α φ}
    (hg : act N' (ev a x) g = ev b x) :
    ev a (res N (testMap α ψ h).op x) = ev b (res N (testMap α ψ h).op x) ↔
      resPoint ψ h g = 1 := by
  rw [ev_res, ev_res, ← hg, res_act]
  constructor
  · intro he
    apply act_injective hN' (x := res N' (testMap α ψ h).op (ev a x))
    rw [act_one]
    exact he.symm
  · intro he
    change _ = act N' _ (resPoint ψ h g)
    rw [he, act_one]

end Points

/-! ### Ideals on a flat cover -/

section FlatCover

variable {A ι : Type*} [CommRing A] [Finite ι] (R : ι → Type*) [∀ j, CommRing (R j)]
  [∀ j, Algebra A (R j)] [∀ j, Module.Flat A (R j)]
  (hs : ∀ 𝔭 : PrimeSpectrum A, ∃ j, 𝔭 ∈ Set.range (PrimeSpectrum.comap (algebraMap A (R j))))

include hs in
private theorem faithfullyFlat_pi : Module.FaithfullyFlat A (∀ j, R j) := by
  classical
  cases nonempty_fintype ι
  have : Module.Flat A (∀ j, R j) :=
    .of_linearEquiv (DirectSum.linearEquivFunOnFintype A ι R).symm
  apply Module.FaithfullyFlat.of_comap_surjective
  intro 𝔭
  obtain ⟨j, 𝔮, rfl⟩ := hs 𝔭
  exact ⟨PrimeSpectrum.comap (Pi.evalRingHom R j) 𝔮, rfl⟩

include hs in
-- Ideals `I j` on the members of a finite flat cover of `Spec A` are zero if they glue and vanish
-- on each member `C i` of a jointly injective family of `A`-algebras.
private theorem ideal_eq_bot_of_flat_cover (I : ∀ j, Ideal (R j))
    (glue : ∀ j k, ∀ x ∈ I k, (x ⊗ₜ 1 : R k ⊗[A] (R j ⧸ I j)) = 0)
    {κ : Type*} (C : κ → Type*) [∀ i, CommRing (C i)] [∀ i, Algebra A (C i)]
    (vanish : ∀ i j, ∀ x ∈ I j, (1 ⊗ₜ x : C i ⊗[A] R j) = 0)
    (inj : ∀ a : A, (∀ i, algebraMap A (C i) a = 0) → a = 0) (k : ι) : I k = ⊥ := by
  classical
  cases nonempty_fintype ι
  have := faithfullyFlat_pi R hs
  have small (a : A) (ha : ∀ j, algebraMap A (R j) a ∈ I j) : a = 0 := by
    refine inj a fun i ↦ ?_
    apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := ∀ j, R j) (C i)
    apply (TensorProduct.comm A (∀ j, R j) (C i)).injective
    apply (TensorProduct.piRight A A (C i) R).injective
    ext j
    simp only [mk_apply, comm_tmul, piRight_apply, piRightHom_tmul, Pi.one_apply, map_zero,
      Pi.zero_apply]
    have h := vanish i j _ (ha j)
    rwa [Algebra.algebraMap_eq_smul_one, ← smul_tmul, ← Algebra.algebraMap_eq_smul_one] at h
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  let φ : A →ₗ[A] ∀ j, R j ⧸ I j := LinearMap.pi fun j ↦ Algebra.linearMap A (R j ⧸ I j)
  have hφ : Function.Injective φ :=
    (injective_iff_map_eq_zero φ).2 fun a ha ↦ small a fun j ↦
      Ideal.Quotient.eq_zero_iff_mem.1 (congrFun ha j)
  have h : (x ⊗ₜ 1 : R k ⊗[A] A) = 0 := by
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := R k) φ hφ
    apply (TensorProduct.piRight A A (R k) fun j ↦ R j ⧸ I j).injective
    ext j
    rw [LinearMap.lTensor_tmul, map_zero, map_zero, piRight_apply, piRightHom_tmul]
    have : φ 1 j = 1 := map_one (algebraMap A (R j ⧸ I j))
    beta_reduce
    rw [this, glue j k x hx]
    rfl
  simpa using congrArg (TensorProduct.rid A (R k)) h

end FlatCover

/-! ### Comparison on a trivializing cover -/

section Cover

-- Every fpqc cover of an affine scheme is refined by a finite flat affine cover.
private theorem exists_finite_flat_cover {A : CommRingCat.{0}} {S : Sieve (Spec A)}
    (h : S ∈ fpqcTopology (Spec A)) :
    ∃ (ι : Type 1) (_ : Finite ι) (R : ι → CommRingCat.{0}) (φ : ∀ j, A ⟶ R j),
      (∀ j, (φ j).hom.Flat) ∧
      (∀ 𝔭 : PrimeSpectrum A, ∃ j, 𝔭 ∈ Set.range (PrimeSpectrum.comap (φ j).hom)) ∧
      (∀ j, S (Spec.map (φ j))) ∧
      Sieve.ofArrows (fun j ↦ Spec (R j)) (fun j ↦ Spec.map (φ j)) ∈ fpqcTopology (Spec A) := by
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at h
  obtain ⟨P, hP, hle⟩ := h
  obtain ⟨U, hU, rfl⟩ := mem_propQCPrecoverage_iff_exists_quasiCompactCover.1 hP
  obtain ⟨V, f, hV, -⟩ := QuasiCompactCover.exists_hom U
  have hf (j) : Spec.map (Spec.preimage (V.f j)) = V.f j := Spec.map_preimage _
  refine ⟨V.I₀, hV, V.X, fun j ↦ Spec.preimage (V.f j), fun j ↦ ?_, fun 𝔭 ↦ ?_, fun j ↦ ?_, ?_⟩
  · rw [← Flat.SpecMap_iff, hf]
    exact V.map_prop j
  · obtain ⟨𝔮, h𝔮⟩ := V.covers 𝔭
    refine ⟨V.idx 𝔭, 𝔮, ?_⟩
    rw [← hf] at h𝔮
    exact h𝔮
  · have h : S (f.h₀ j ≫ U.f (f.s₀ j)) := S.downward_closed (hle _ _ ⟨f.s₀ j⟩) _
    have he : f.h₀ j ≫ U.f (f.s₀ j) = V.f j := f.w₀ j
    rwa [hf, ← he]
  · simp only [hf]
    exact Precoverage.generate_mem_toGrothendieck
      (mem_propQCPrecoverage_iff_exists_quasiCompactCover.2 ⟨V.cover, inferInstance, rfl⟩)

variable {E : Type} [CommRing E] {G : Over (Spec (.of E))} [GrpObj G]
  {A : CommRingCat.{0}} {α : CommRingCat.of E ⟶ A}
  {N N' : Action (topology E (Over.mk (Spec.map α))) (groupSheaf E G _)}

-- A torsor over `Spec A` has sections over a finite flat affine cover, whose members cover every
-- test.
private theorem exists_trivializing_cover
    (hN : IsTorsor _ _ N) :
    ∃ (ι : Type 1) (_ : Finite ι) (R : ι → CommRingCat.{0}) (φ : ∀ j, A ⟶ R j),
      (∀ j, (φ j).hom.Flat) ∧
      (∀ 𝔭 : PrimeSpectrum A, ∃ j, 𝔭 ∈ Set.range (PrimeSpectrum.comap (φ j).hom)) ∧
      (∀ j, Nonempty (Sections G α N (φ j))) ∧
      ∀ Y : Site E (Over.mk (Spec.map α)), ∃ S ∈ topology E (Over.mk (Spec.map α)) Y,
        ∀ ⦃Z⦄ (f : Z ⟶ Y), S f → ∃ j, Nonempty (Z ⟶ affineTest α (φ j)) := by
  let I : Site E (Over.mk (Spec.map α)) := Over.mk (𝟙 (Over.mk (Spec.map α)))
  have hs : Sheaf.IsLocallySurjective (terminal.from N.sheaf) :=
    (Sheaf.isLocallySurjective_iff_epi _).2 hN.1
  let t : (⊤_ Sheaf (topology E (Over.mk (Spec.map α))) (Type 1)).obj.obj (op I) :=
    (terminal.from (Sheaf.terminal (topology E (Over.mk (Spec.map α)))
      Types.isTerminalPUnit.{1})).hom.app (op I) PUnit.unit
  have hS := Presheaf.imageSieve_mem (topology E (Over.mk (Spec.map α)))
    (terminal.from N.sheaf).hom t
  rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff] at hS
  obtain ⟨ι, hι, R, φ, hφ, hsurj, hmem, hgen⟩ := exists_finite_flat_cover hS
  refine ⟨ι, hι, R, φ, hφ, hsurj, fun j ↦ ?_, fun Y ↦ ?_⟩
  · have h := hmem j
    rw [Sieve.overEquiv_iff, Sieve.overEquiv_iff] at h
    obtain ⟨x, -⟩ := h
    exact ⟨N.sheaf.obj.map (Over.homMk (𝟙 _) (by simp) : affineTest α (φ j) ⟶ _).op x⟩
  · let T : Sieve I := (Sieve.overEquiv I).symm ((Sieve.overEquiv I.left).symm
      (Sieve.ofArrows (fun j ↦ Spec (R j)) (fun j ↦ Spec.map (φ j))))
    have hT : T ∈ topology E (Over.mk (Spec.map α)) I := by
      rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff]
      simp only [T, OrderIso.apply_symm_apply]
      exact hgen
    let u : Y ⟶ I := Over.homMk Y.hom (Category.comp_id _)
    refine ⟨T.pullback u, (topology E _).pullback_stable u hT, fun Z f hf ↦ ?_⟩
    have h : (Sieve.ofArrows (fun j ↦ Spec (R j)) (fun j ↦ Spec.map (φ j)))
        (f ≫ u).left.left := by
      rw [← Sieve.overEquiv_symm_iff (Y := I.left), ← Sieve.overEquiv_symm_iff]
      exact hf
    obtain ⟨j, v, hv⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 h
    have hZ : v ≫ Spec.map (φ j) = Z.hom.left := by
      rw [← hv]
      exact congrArg CommaMorphism.left (Over.w f)
    refine ⟨j, ⟨Over.homMk (Over.homMk v ?_) ?_⟩⟩
    · change v ≫ Spec.map (φ j) ≫ Spec.map α = Z.left.hom
      rw [← Category.assoc, hZ]
      exact Over.w Z.hom
    · apply Over.OverMorphism.ext
      exact hZ

private theorem ev_eq_of_flat_cover [IsAffine G.left] (hN : IsIso (actionPair _ _ N))
    (hN' : IsIso (actionPair _ _ N')) (a b : N ⟶ N')
    {ι : Type*} [Finite ι] (R : ι → CommRingCat.{0}) (φ : ∀ j, A ⟶ R j)
    (hφ : ∀ j, (φ j).hom.Flat)
    (hs : ∀ 𝔭 : PrimeSpectrum A, ∃ j, 𝔭 ∈ Set.range (PrimeSpectrum.comap (φ j).hom))
    (x : ∀ j, Sections G α N (φ j))
    {κ : Type*} (C : κ → CommRingCat.{0}) (ψ : ∀ i, A ⟶ C i)
    (inj : ∀ r : A, (∀ i, ψ i r = 0) → r = 0)
    (test : ∀ i, ∃ y : Sections G α N (ψ i), ev a y = ev b y) (j : ι) :
    ev a (x j) = ev b (x j) := by
  choose g hg using fun j ↦ exists_act_eq hN' (ev a (x j)) (ev b (x j))
  let (j : ι) : Algebra A (R j) := (φ j).hom.toAlgebra
  let (i : κ) : Algebra A (C i) := (ψ i).hom.toAlgebra
  have (j : ι) : Module.Flat A (R j) := hφ j
  have key : trivialIdeal (g j) = ⊥ := by
    refine ideal_eq_bot_of_flat_cover (A := A) (fun j ↦ R j) hs (fun j ↦ trivialIdeal (g j)) ?_
      (fun i ↦ C i) ?_ inj j
    · intro j k r hr
      let T : CommRingCat.{0} := .of (R k ⊗[A] (R j ⧸ trivialIdeal (g j)))
      let u : R j ⟶ T := CommRingCat.ofHom ((Algebra.TensorProduct.includeRight.toRingHom).comp
        (Ideal.Quotient.mk (trivialIdeal (g j))))
      let v : R k ⟶ T := CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
      have huv : φ j ≫ u = φ k ≫ v := by
        ext r
        change (1 : R k) ⊗ₜ[A] (algebraMap A (R j ⧸ trivialIdeal (g j)) r) =
          (algebraMap A (R k) r) ⊗ₜ[A] (1 : R j ⧸ trivialIdeal (g j))
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_tmul]
      have hu : resPoint u huv (g j) = 1 := by
        rw [resPoint_eq_one_iff]
        intro r hr
        change (1 : R k) ⊗ₜ[A] (Ideal.Quotient.mk (trivialIdeal (g j)) r) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.2 hr, tmul_zero]
      have h₁ := (ev_res_eq_iff hN' a b u huv (hg j)).2 hu
      have h₂ := ev_eq_of_eq hN a b (𝟙 _) h₁ (res N (testMap α v rfl).op (x k))
      have h₃ := (ev_res_eq_iff hN' a b v rfl (hg k)).1 h₂
      exact (resPoint_eq_one_iff v rfl (g k)).1 h₃ r hr
    · intro i j r hr
      let T : CommRingCat.{0} := .of (C i ⊗[A] R j)
      let u : C i ⟶ T := CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
      let v : R j ⟶ T := CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
      have huv : ψ i ≫ u = φ j ≫ v := by
        ext r
        change (algebraMap A (C i) r) ⊗ₜ[A] (1 : R j) = (1 : C i) ⊗ₜ[A] (algebraMap A (R j) r)
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_tmul]
      obtain ⟨y, hy⟩ := test i
      have h₂ := ev_eq_of_eq hN a b (testMap α u huv).op hy (res N (testMap α v rfl).op (x j))
      have h₃ := (ev_res_eq_iff hN' a b v rfl (hg j)).1 h₂
      exact (resPoint_eq_one_iff v rfl (g j)).1 h₃ r hr
  rw [← hg j, eq_one_of_trivialIdeal_eq_bot _ key, act_one]

/-- **Maps of fpqc torsors are detected by injective families of affine tests.** Let `E` be a
commutative ring, `G` an affine group scheme over `E`, `A` an `E`-algebra with structure map `α`,
and `N`, `N'` two fpqc `G`-torsors over `Spec A`. Let `ψ i : A → C i` be a family of ring maps such
that only `0` lies in all their kernels. If for every `i` two equivariant maps `a, b : N → N'` agree
at some section of `N` over `Spec (C i)`, then `a = b`. -/
theorem hom_ext_of_injective_tests [IsAffineHom G.hom]
    {N N' : Action (topology E (Over.mk (Spec.map α))) (groupSheaf E G (Over.mk (Spec.map α)))}
    (hN : IsTorsor _ _ N) (hN' : IsTorsor _ _ N') (a b : N ⟶ N')
    {κ : Type*} (C : κ → CommRingCat.{0}) (ψ : ∀ i, A ⟶ C i)
    (inj : ∀ r : A, (∀ i, ψ i r = 0) → r = 0)
    (test : ∀ i, ∃ y : N.sheaf.obj.obj (op (affineTest α (ψ i))),
      a.val.hom.app (op (affineTest α (ψ i))) y = b.val.hom.app (op (affineTest α (ψ i))) y) :
    a = b := by
  have : IsAffine G.left := isAffine_of_isAffineHom G.hom
  obtain ⟨ι, _, R, φ, hφ, hs, hx, hcov⟩ := exists_trivializing_cover hN
  have h := ev_eq_of_flat_cover hN.2 hN'.2 a b R φ hφ hs (fun j ↦ (hx j).some) C ψ inj test
  apply Subtype.ext
  apply Sheaf.hom_ext
  ext Y y
  obtain ⟨S, hS, hZ⟩ := hcov Y.unop
  refine (((isSheaf_iff_isSheaf_of_type _ _).1 N'.sheaf.property).isSeparated S hS).ext
    fun Z f hf ↦ ?_
  obtain ⟨j, ⟨u⟩⟩ := hZ f hf
  have he := ev_eq_of_eq hN.2 a b u.op (h j) (res N f.op y)
  rwa [ev_res, ev_res] at he

end Cover

end MathlibExt.AlgebraicGeometry.FpqcTorsorMorphisms
