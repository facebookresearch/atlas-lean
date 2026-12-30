/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.PencilInvariantOpen
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.PencilBaseChange

@[expose] public noncomputable section

/-!
# Choice of a cyclic parameter scheme
-/

namespace MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CurveVectorBundles
open MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u
variable {k : Type u} [Field k] {n : ℕ} {ζ : k} {B : Over (Spec (.of k))}

-- Evaluation of a global function at a rational point of the base.
def evalSec (x : 𝟙_ (Over (Spec (.of k))) ⟶ B) : Γ(B.left, ⊤) →+* k :=
  (Scheme.ΓSpecIso (.of k)).hom.hom.comp x.left.appTop.hom

-- Evaluation preserves scalars.
private theorem evalSec_scalar (x : 𝟙_ (Over (Spec (.of k))) ⟶ B) (c : k) :
    evalSec x (globalScalarMap B.hom c) = c := by
  have h := congrArg Scheme.Hom.appTop (Over.w x)
  change Scheme.Hom.appTop (x.left ≫ B.hom) = Scheme.Hom.appTop (𝟙 (Spec (.of k))) at h
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h
  have h1 : x.left.appTop (globalScalarMap B.hom c) = (Scheme.ΓSpecIso (.of k)).inv c :=
    ConcreteCategory.congr_hom h _
  exact (congrArg (Scheme.ΓSpecIso (.of k)).hom h1).trans (Iso.inv_hom_id_apply _ _)

-- An integral scheme `base` of finite type over `k` on which every line bundle is trivial, with a
-- map `g` to the parameter plane whose image lies in `W` and an endomorphism `σ` with `σ ^ n = 1`,
-- such that: the pulled-back coordinate `u` is a unit fixed by `σ`; `σ` multiplies the pulled-back
-- coordinate `z` by `ζ`; `p` does not vanish at the parameters of any rational point; and `u` is
-- not the product of the first `n` iterates under `σ` of any global function.
structure ParameterOpen (n : ℕ) (ζ : k) (p : PlaneRing k)
    (W : (affineOver k (PlaneRing k)).left.Opens) where
  -- The parameter scheme.
  base : Over (Spec (.of k))
  [integral : IsIntegral base.left]
  [finite : LocallyOfFiniteType base.hom]
  [compact : QuasiCompact base.hom]
  pic : ∀ L : base.left.Modules, IsLineBundle L → Nonempty (L ≅ structureModule base.left)
  -- Inclusion in the parameter plane.
  g : base ⟶ affineOver k (PlaneRing k)
  mem : ∀ x, g.left x ∈ W
  -- The cyclic symmetry.
  σ : base ⟶ base
  period : iterHom σ n = 𝟙 _
  unit : IsUnit (g.left.appTop (planeParams k).u)
  fix : σ.left.appTop (g.left.appTop (planeParams k).u) = g.left.appTop (planeParams k).u
  scale : σ.left.appTop (g.left.appTop (planeParams k).z) =
    globalScalarMap base.hom ζ * g.left.appTop (planeParams k).z
  good : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ base, MvPolynomial.eval
    ![evalSec x (g.left.appTop (planeParams k).u),
      evalSec x (g.left.appTop (planeParams k).z)] p ≠ 0
  noNorm : ∀ a : Γ(base.left, ⊤), ∏ i ∈ Finset.range n, σ.left.appTop^[i] a ≠
    g.left.appTop (planeParams k).u

attribute [instance] ParameterOpen.integral ParameterOpen.finite ParameterOpen.compact

private theorem exists_basic (W : (affineOver k (PlaneRing k)).left.Opens) (hw : planeOne k ∈ W) :
    ∃ q : PlaneRing k, q ≠ 0 ∧ ∀ x : PrimeSpectrum (PlaneRing k), x ∈ PrimeSpectrum.basicOpen q →
      x ∈ W := by
  obtain ⟨V, ⟨q, rfl⟩, hx, h⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens (R :=
    PlaneRing k)).exists_subset_of_mem_open
    (a := (planeOne k : PrimeSpectrum (PlaneRing k))) hw W.isOpen
  refine ⟨q, ?_, fun _ ↦ @h _⟩
  intro h0
  rw [h0] at hx
  exact (PrimeSpectrum.mem_basicOpen (0 : PlaneRing k) _).mp hx (Ideal.zero_mem _)

private theorem point_mem {A : Type u} [CommRing A] (f : PlaneRing k →+* A)
    {q : PlaneRing k} (hq : IsUnit (f q)) (y : PrimeSpectrum A) :
    PrimeSpectrum.comap f y ∈ PrimeSpectrum.basicOpen q := by
  rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  exact fun h ↦ y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hq)

variable {d : PlaneRing k}

-- The inclusion of a principal open in the parameter plane.
private def planeIn (d : PlaneRing k) : affineOver k (Localization.Away d) ⟶ affineOver k
    (PlaneRing k) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap (PlaneRing k) (Localization.Away d)))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1)

-- The substitution on the invariant open as a morphism over the field.
private def openAut (hd : torusPolyMap ζ d = d) :
    affineOver k (Localization.Away d) ⟶ affineOver k (Localization.Away d) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (openMap hd))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext1
    exact RingHom.ext (openMap_scalar hd))

private theorem openAut_period (hd : torusPolyMap ζ d = d) (h : ζ ^ n = 1) :
    iterHom (openAut hd) n = 𝟙 _ := by
  apply Over.OverMorphism.ext
  rw [iterHom_left]
  refine (iterHom_spec_map (R := CommRingCat.of (Localization.Away d)) (openMap hd) n).trans ?_
  rw [openMap_period hd h]
  exact Spec.map_id _

-- Polynomial functions restricted to the principal open.
private def polySec (d : PlaneRing k) : PlaneRing k →+* Γ((affineOver k
    (Localization.Away d)).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away d))).inv.hom.comp (algebraMap _ _)

private theorem polySec_X (d : PlaneRing k) (j : Fin 2) :
    (planeIn d).left.appTop (affSec (k := k) (MvPolynomial.X j : PlaneRing k)) =
      polySec d (MvPolynomial.X j) :=
  (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap (PlaneRing k) (Localization.Away d)))) _).symm

private theorem polySec_C (d : PlaneRing k) (a : k) :
    polySec d (MvPolynomial.C a) = globalScalarMap (affineOver k (Localization.Away d)).hom a := by
  change (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away d))).inv
    (algebraMap (PlaneRing k) (Localization.Away d) (algebraMap k (PlaneRing k) a)) = _
  rw [← IsScalarTower.algebraMap_apply]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap k (Localization.Away d)))) a

private theorem openAut_polySec (hd : torusPolyMap ζ d = d) (p : PlaneRing k) :
    (openAut hd).left.appTop (polySec d p) = polySec d (torusPolyMap ζ p) := by
  have e := (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (openMap hd))) (algebraMap _ (Localization.Away d) p)).symm
  exact e.trans (congrArg (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away d))).inv
    (openMap_algebraMap hd p))

private theorem eval_polySec (p : PlaneRing k) (x : 𝟙_ (Over (Spec (.of k))) ⟶
    affineOver k (Localization.Away d)) : evalSec x (polySec d p) =
    MvPolynomial.eval ![evalSec x ((planeIn d).left.appTop (planeParams k).u),
      evalSec x ((planeIn d).left.appTop (planeParams k).z)] p := by
  have h : (evalSec x).comp (polySec d) =
      MvPolynomial.eval ![evalSec x ((planeIn d).left.appTop (planeParams k).u),
        evalSec x ((planeIn d).left.appTop (planeParams k).z)] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, polySec_C, evalSec_scalar, MvPolynomial.eval_C]
    · intro i
      rw [RingHom.comp_apply, MvPolynomial.eval_X]
      fin_cases i <;> simp [planeParams, polySec_X]
  exact DFunLike.congr_fun h p

private theorem openAut_noNorm (hd : torusPolyMap ζ d = d) (h0 : d ≠ 0) (hz : ζ ≠ 0)
    (hn : 1 < n) (a : Γ((affineOver k (Localization.Away d)).left, ⊤)) :
    ∏ i ∈ Finset.range n, (openAut hd).left.appTop^[i] a ≠
      (planeIn d).left.appTop (planeParams k).u := by
  let e := Scheme.ΓSpecIso (CommRingCat.of (Localization.Away d))
  have he (x) : e.hom ((openAut hd).left.appTop x) = openMap hd (e.hom x) :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (openMap hd))) x
  have hit (i : ℕ) : e.hom ((openAut hd).left.appTop^[i] a) = (openMap hd)^[i] (e.hom a) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', he, ih, Function.iterate_succ_apply']
  intro h
  change _ = (planeIn d).left.appTop (affSec (k := k) (MvPolynomial.X 0 : PlaneRing k)) at h
  rw [polySec_X] at h
  let Φ : Γ((affineOver k (Localization.Away d)).left, ⊤) →+* Localization.Away d := e.hom.hom
  have heq := congrArg Φ h
  rw [map_prod] at heq
  have hit' (i : ℕ) : Φ ((openAut hd).left.appTop^[i] a) = (openMap hd)^[i] (Φ a) := hit i
  simp_rw [hit'] at heq
  exact noNorm_openMap hd h0 hz hn (e.hom a) (heq.trans (Iso.inv_hom_id_apply e _))

private theorem unit_of_dvd {p : PlaneRing k} (h : p ∣ d) : IsUnit (polySec d p) :=
  (isUnit_of_dvd_unit (map_dvd (algebraMap _ (Localization.Away d)) h)
    (IsLocalization.Away.algebraMap_isUnit d)).map
      (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away d))).inv.hom

-- Every nonempty principal open and neighbourhood of the distinguished point have a
-- common invariant affine refinement with the non-norm property.
theorem exists_parameterOpen (hn : 1 < n) (hz : ζ ^ n = 1) (hζ : ζ ≠ 0)
    (p : PlaneRing k) (hp : p ≠ 0) (W : (affineOver k (PlaneRing k)).left.Opens)
    (hw : planeOne k ∈ W) : Nonempty (ParameterOpen n ζ p W) := by
  obtain ⟨q, hq, hW⟩ := exists_basic W hw
  obtain ⟨d, h0, hd, hu, hpq⟩ := exists_invariant_poly (zero_lt_one.trans hn) hz hζ (p * q)
    (mul_ne_zero hp hq)
  let A := Localization.Away d
  have : IsDomain A := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
  have : UniqueFactorizationMonoid A :=
    inferInstanceAs (UniqueFactorizationMonoid (Localization.Away d))
  have : Algebra.FiniteType k A := Algebra.FiniteType.trans (S := PlaneRing k) inferInstance
    (IsLocalization.finiteType_of_monoid_fg (.powers d) _)
  have hft : LocallyOfFiniteType (affineOver k A).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      ((RingHom.finiteType_algebraMap (A := k) (B := A)).mpr inferInstance)
  have hi : IsIntegral (affineOver k A).left := inferInstanceAs (IsIntegral (Spec (.of A)))
  have hc : QuasiCompact (affineOver k A).hom := inferInstanceAs (QuasiCompact (Spec.map _))
  have hq' : q ∣ d := dvd_trans (dvd_mul_left _ _) hpq
  have hp' : p ∣ d := dvd_trans (dvd_mul_right _ _) hpq
  refine ⟨{ base := affineOver k A
            pic := fun L hL ↦ nonempty_iso_structureModule_of_isLineBundle_spec (A := A) hL
            g := planeIn d
            mem := fun x ↦ hW _ (point_mem (algebraMap _ A) (isUnit_of_dvd_unit
              (map_dvd _ hq') (IsLocalization.Away.algebraMap_isUnit d)) x)
            σ := openAut hd
            period := openAut_period hd hz
            unit := ?_
            fix := ?_
            scale := ?_
            good := ?_
            noNorm := openAut_noNorm hd h0 hζ hn }⟩
  · exact (polySec_X d 0).symm ▸ unit_of_dvd hu
  · change (openAut hd).left.appTop ((planeIn d).left.appTop (affSec
      (k := k) (MvPolynomial.X 0 : PlaneRing k))) = _
    rw [polySec_X, openAut_polySec, torusPolyMap_X0]
    exact (polySec_X d 0).symm
  · change (openAut hd).left.appTop ((planeIn d).left.appTop (affSec
      (k := k) (MvPolynomial.X 1 : PlaneRing k))) = _
    rw [polySec_X, openAut_polySec, torusPolyMap_X1, map_mul, polySec_C]
    exact congrArg (_ * ·) (polySec_X d 1).symm
  · intro x
    rw [← eval_polySec]
    exact ((unit_of_dvd hp').map (evalSec x)).ne_zero

end MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal
