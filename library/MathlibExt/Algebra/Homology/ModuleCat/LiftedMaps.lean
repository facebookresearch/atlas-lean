/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import MathlibExt.Algebra.Homology.ShortComplex.PreservesHomology
public import MathlibExt.Algebra.Homology.Functor

/-!
# Complex and homology maps across module carrier universes

Let R be a ring and c any complex shape. Degreewise R-linear maps between complexes
in independently sized module categories induce a chain map after the native universe-lift
functors place both complexes in a common category. The only compatibility condition is
commutation with the differentials.

Native homology preservation for the exact lift functors then gives an R-linear map
between the original homology carriers. Identity, composition and the comparison with
an ordinary chain map retain the actual degree maps and the canonical homology comparisons.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe z uR uI uK uL uT

namespace ModuleCat.LiftedComplexMaps

variable {R : Type uR} [Ring R] {ι : Type uI} {c : ComplexShape ι}

/-- Apply the native exact universe-lift functor to a complex of R-modules of any shape.
The additional height z is enlarged by the ring and source carrier universes. -/
abbrev complexAt (K : HomologicalComplex (ModuleCat.{uK} R) c) :
    HomologicalComplex (ModuleCat.{max uR uK z} R) c :=
  ((ModuleCat.uliftFunctor.{max uR uK z, uK} R).mapHomologicalComplex c).obj K

section Maps

variable {K : HomologicalComplex (ModuleCat.{uK} R) c}
  {L : HomologicalComplex (ModuleCat.{uL} R) c}

/-- Actual degreewise R-linear maps commuting with d define a chain map at a common
lift height. No relation between the two original carrier universes is assumed. -/
def mapAt (f : ∀ i, K.X i →ₗ[R] L.X i)
    (hf : ∀ i j, c.Rel i j →
      (L.d i j).hom.comp (f i) = (f j).comp (K.d i j).hom) :
    complexAt.{max uK uL z} K ⟶ complexAt.{max uK uL z} L where
  f i := ModuleCat.ofHom
    ((ULift.moduleEquiv : ULift.{max uR uK uL z} (L.X i) ≃ₗ[R] L.X i).symm.toLinearMap.comp
      ((f i).comp
        (ULift.moduleEquiv : ULift.{max uR uK uL z} (K.X i) ≃ₗ[R] K.X i).toLinearMap))
  comm' i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ULift.up ((L.d i j).hom (f i x.down)) =
      ULift.up (f j ((K.d i j).hom x.down))
    exact congrArg ULift.up (LinearMap.congr_fun (hf i j hij) x.down)

/-- The lifted chain map has the literal value up(f_i(x)) on up(x). -/
@[simp]
theorem mapAt_f_up (f : ∀ i, K.X i →ₗ[R] L.X i)
    (hf : ∀ i j, c.Rel i j →
      (L.d i j).hom.comp (f i) = (f j).comp (K.d i j).hom)
    (i : ι) (x : K.X i) :
    ((mapAt.{z} f hf).f i).hom (ULift.up x) = ULift.up (f i x) := rfl

/-- Equal degree maps give equal lifted chain maps; proofs of their chain laws
do not constitute extra data in this equality. -/
theorem mapAt_congr (f g : ∀ i, K.X i →ₗ[R] L.X i)
    (hf : ∀ i j, c.Rel i j →
      (L.d i j).hom.comp (f i) = (f j).comp (K.d i j).hom)
    (hg : ∀ i j, c.Rel i j →
      (L.d i j).hom.comp (g i) = (g j).comp (K.d i j).hom)
    (hfg : ∀ i, f i = g i) : mapAt.{z} f hf = mapAt.{z} g hg := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ULift.up (f i x.down) = ULift.up (g i x.down)
  rw [hfg i]

end Maps

/-- The lift of the identity degree maps is the identity of the lifted complex. -/
@[simp]
theorem mapAt_id (K : HomologicalComplex (ModuleCat.{uK} R) c) :
    mapAt.{z} (fun i => LinearMap.id : ∀ i, K.X i →ₗ[R] K.X i)
        (by intro i j _; rfl) = 𝟙 (complexAt.{z} K) := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  rfl

/-- In one module carrier category, the cross-world constructor is exactly the
native induced-complex functor applied to the original chain map. -/
theorem mapAt_ofHom {K L : HomologicalComplex (ModuleCat.{uK} R) c} (φ : K ⟶ L) :
    mapAt.{z} (fun i => (φ.f i).hom)
        (fun i j _ => congrArg ModuleCat.Hom.hom (φ.comm i j)) =
      ((ModuleCat.uliftFunctor.{max uR uK z, uK} R).mapHomologicalComplex c).map φ := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  rfl

section Composition

variable {K : HomologicalComplex (ModuleCat.{uK} R) c}
  {L : HomologicalComplex (ModuleCat.{uL} R) c}
  {T : HomologicalComplex (ModuleCat.{uT} R) c}
  (f : ∀ i, K.X i →ₗ[R] L.X i) (g : ∀ i, L.X i →ₗ[R] T.X i)
  (hf : ∀ i j, c.Rel i j →
    (L.d i j).hom.comp (f i) = (f j).comp (K.d i j).hom)
  (hg : ∀ i j, c.Rel i j →
    (T.d i j).hom.comp (g i) = (g j).comp (L.d i j).hom)

include hf hg in
private theorem comm_comp : ∀ i j, c.Rel i j →
    (T.d i j).hom.comp ((g i).comp (f i)) =
      ((g j).comp (f j)).comp (K.d i j).hom := by
  intro i j hij
  apply LinearMap.ext
  intro x
  exact (LinearMap.congr_fun (hg i j hij) (f i x)).trans
    (congrArg (g j) (LinearMap.congr_fun (hf i j hij) x))

/-- Composition uses a common height containing all three carrier universes.
It is the lift of the actual composites g_i ∘ f_i. -/
theorem mapAt_comp :
    mapAt.{max uT z} f hf ≫ mapAt.{max uK z} g hg =
      mapAt.{max uL z} (fun i => (g i).comp (f i)) (by exact comm_comp f g hf hg) := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

end Composition

private abbrev homologyIsoAt (K : HomologicalComplex (ModuleCat.{uK} R) c) (i : ι) :
    (complexAt.{z} K).homology i ≅
      (ModuleCat.uliftFunctor.{max uR uK z, uK} R).obj (K.homology i) :=
  (HomologicalComplex.mapHomologyFunctorIso (c := c) i
    (ModuleCat.uliftFunctor.{max uR uK z, uK} R)).app K

section Homology

variable {K : HomologicalComplex (ModuleCat.{uK} R) c}
  {L : HomologicalComplex (ModuleCat.{uL} R) c}

/-- The induced R-linear map on the original homology carriers is obtained from
the lifted chain map and the canonical homology comparisons of the exact lift functors.
Neither a homology isomorphism nor an equality of carrier universes is supplied as input. -/
def rawHomologyMapAt (f : ∀ i, K.X i →ₗ[R] L.X i)
    (hf : ∀ i j, c.Rel i j →
      (L.d i j).hom.comp (f i) = (f j).comp (K.d i j).hom) (i : ι) :
    K.homology i →ₗ[R] L.homology i :=
  let eK := (HomologicalComplex.mapHomologyFunctorIso (c := c) i
    (ModuleCat.uliftFunctor.{max uR uK uL z, uK} R)).app K
  let eL := (HomologicalComplex.mapHomologyFunctorIso (c := c) i
    (ModuleCat.uliftFunctor.{max uR uK uL z, uL} R)).app L
  (ULift.moduleEquiv : ULift.{max uR uK uL z} (L.homology i) ≃ₗ[R]
    L.homology i).toLinearMap.comp
      (eL.hom.hom.comp
        ((HomologicalComplex.homologyMap (mapAt.{z} f hf) i).hom.comp
          (eK.inv.hom.comp
            (ULift.moduleEquiv : ULift.{max uR uK uL z} (K.homology i) ≃ₗ[R]
              K.homology i).symm.toLinearMap)))

/-- Equal degree maps induce equal maps on the original homology carriers, regardless
of which proofs of differential commutation are used. -/
theorem rawHomologyMapAt_congr
    (f g : ∀ i, K.X i →ₗ[R] L.X i)
    (hf : ∀ i j, c.Rel i j →
      (L.d i j).hom.comp (f i) = (f j).comp (K.d i j).hom)
    (hg : ∀ i j, c.Rel i j →
      (L.d i j).hom.comp (g i) = (g j).comp (K.d i j).hom)
    (hfg : ∀ i, f i = g i) (i : ι) :
    rawHomologyMapAt.{z} f hf i = rawHomologyMapAt.{z} g hg i := by
  unfold rawHomologyMapAt
  rw [mapAt_congr f g hf hg hfg]

/-- The identity degree maps act as the identity on the original homology carrier,
at every additional lift height. -/
@[simp]
theorem rawHomologyMapAt_id (K : HomologicalComplex (ModuleCat.{uK} R) c) (i : ι) :
    rawHomologyMapAt.{z} (fun j => LinearMap.id : ∀ j, K.X j →ₗ[R] K.X j)
        (by intro a b _; rfl) i = LinearMap.id := by
  let e := homologyIsoAt.{z} K i
  change (ULift.moduleEquiv : ULift.{max uR uK z} (K.homology i) ≃ₗ[R]
      K.homology i).toLinearMap.comp
    (e.hom.hom.comp
      ((HomologicalComplex.homologyMap
        (mapAt.{z} (fun j => LinearMap.id : ∀ j, K.X j →ₗ[R] K.X j)
          (by intro a b hab; rfl)) i).hom.comp
        (e.inv.hom.comp (ULift.moduleEquiv :
          ULift.{max uR uK z} (K.homology i) ≃ₗ[R] K.homology i).symm.toLinearMap))) = _
  rw [mapAt_id, HomologicalComplex.homologyMap_id]
  apply LinearMap.ext
  intro x
  change (e.hom.hom (e.inv.hom (ULift.up x))).down = x
  have hx := congrArg
    (fun q : (ModuleCat.uliftFunctor.{max uR uK z, uK} R).obj (K.homology i) ⟶
        (ModuleCat.uliftFunctor.{max uR uK z, uK} R).obj (K.homology i) =>
      q.hom (ULift.up x)) e.inv_hom_id
  exact congrArg ULift.down hx

end Homology

/-- On an ordinary chain map, the original-carrier construction recovers the
native homology map. This identifies the action rather than a second homology encoding. -/
theorem rawHomologyMapAt_ofHom {K L : HomologicalComplex (ModuleCat.{uK} R) c}
    (φ : K ⟶ L) (i : ι) :
    rawHomologyMapAt.{z} (fun j => (φ.f j).hom)
        (fun a b _ => congrArg ModuleCat.Hom.hom (φ.comm a b)) i =
      (HomologicalComplex.homologyMap φ i).hom := by
  let F := ModuleCat.uliftFunctor.{max uR uK z, uK} R
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{max uR uK z} R) c i
  let eK := homologyIsoAt.{z} K i
  let eL := homologyIsoAt.{z} L i
  let t : complexAt.{z} K ⟶ complexAt.{z} L := (F.mapHomologicalComplex c).map φ
  have hnat : H.map t ≫ eL.hom =
      eK.hom ≫ F.map (HomologicalComplex.homologyMap φ i) := by
    have hh := (HomologicalComplex.mapHomologyFunctorIso (c := c) i F).hom.naturality φ
    change H.map t ≫ eL.hom =
      eK.hom ≫ F.map (HomologicalComplex.homologyMap φ i) at hh
    exact hh
  have hrec : eK.inv ≫ H.map t ≫ eL.hom =
      F.map (HomologicalComplex.homologyMap φ i) := by
    calc
      _ = eK.inv ≫ (eK.hom ≫ F.map (HomologicalComplex.homologyMap φ i)) :=
        congrArg (fun q => eK.inv ≫ q) hnat
      _ = _ := by rw [Iso.inv_hom_id_assoc]
  change (ULift.moduleEquiv : ULift.{max uR uK z} (L.homology i) ≃ₗ[R]
      L.homology i).toLinearMap.comp
    (eL.hom.hom.comp
      ((HomologicalComplex.homologyMap
        (mapAt.{z} (fun j => (φ.f j).hom)
          (fun a b _ => congrArg ModuleCat.Hom.hom (φ.comm a b))) i).hom.comp
        (eK.inv.hom.comp (ULift.moduleEquiv :
          ULift.{max uR uK z} (K.homology i) ≃ₗ[R] K.homology i).symm.toLinearMap))) = _
  rw [mapAt_ofHom]
  apply LinearMap.ext
  intro x
  change (eL.hom.hom ((H.map t).hom (eK.inv.hom (ULift.up x)))).down =
    (HomologicalComplex.homologyMap φ i).hom x
  have hx := congrArg
    (fun q : F.obj (K.homology i) ⟶ F.obj (L.homology i) => q.hom (ULift.up x)) hrec
  exact congrArg ULift.down hx

section HomologyComposition

variable {K : HomologicalComplex (ModuleCat.{uK} R) c}
  {L : HomologicalComplex (ModuleCat.{uL} R) c}
  {T : HomologicalComplex (ModuleCat.{uT} R) c}
  (f : ∀ i, K.X i →ₗ[R] L.X i) (g : ∀ i, L.X i →ₗ[R] T.X i)
  (hf : ∀ i j, c.Rel i j →
    (L.d i j).hom.comp (f i) = (f j).comp (K.d i j).hom)
  (hg : ∀ i j, c.Rel i j →
    (T.d i j).hom.comp (g i) = (g j).comp (L.d i j).hom)

/-- At the joint lift height, the original-carrier homology maps compose in the
same order as the actual degree maps, for arbitrary shapes and carrier universes. -/
theorem rawHomologyMapAt_comp (i : ι) :
    (rawHomologyMapAt.{max uK z} g hg i).comp (rawHomologyMapAt.{max uT z} f hf i) =
      rawHomologyMapAt.{max uL z} (fun j => (g j).comp (f j))
        (by exact comm_comp f g hf hg) i := by
  let eK := homologyIsoAt.{max uL uT z} K i
  let eL := homologyIsoAt.{max uK uT z} L i
  let eT := homologyIsoAt.{max uK uL z} T i
  let φ := mapAt.{max uT z} f hf
  let ψ := mapAt.{max uK z} g hg
  let χ := mapAt.{max uL z} (fun j => (g j).comp (f j)) (comm_comp f g hf hg)
  let hφ := HomologicalComplex.homologyMap φ i
  let hψ := HomologicalComplex.homologyMap ψ i
  let hχ := HomologicalComplex.homologyMap χ i
  have hc : hφ ≫ hψ = hχ := by
    rw [← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun q => HomologicalComplex.homologyMap q i) (mapAt_comp.{z} f g hf hg)
  apply LinearMap.ext
  intro x
  let input : (complexAt.{max uL uT z} K).homology i := eK.inv.hom (ULift.up x)
  let v : (complexAt.{max uK uT z} L).homology i := hφ.hom input
  let readOutput (y : (complexAt.{max uK uL z} T).homology i) : T.homology i :=
    (eT.hom.hom y).down
  change readOutput (hψ.hom (eL.inv.hom (eL.hom.hom v))) = readOutput (hχ.hom input)
  have hcancel : eL.inv.hom (eL.hom.hom v) = v :=
    congrArg (fun q : (complexAt.{max uK uT z} L).homology i ⟶
      (complexAt.{max uK uT z} L).homology i => q.hom v) eL.hom_inv_id
  have hcomp : hψ.hom v = hχ.hom input :=
    congrArg (fun q : (complexAt.{max uL uT z} K).homology i ⟶
      (complexAt.{max uK uL z} T).homology i => q.hom input) hc
  exact congrArg readOutput (Eq.trans (congrArg (fun y => hψ.hom y) hcancel) hcomp)

end HomologyComposition

end ModuleCat.LiftedComplexMaps
