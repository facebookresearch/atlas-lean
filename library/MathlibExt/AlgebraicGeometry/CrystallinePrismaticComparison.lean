/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import MathlibExt.AlgebraicGeometry.CrystallinePrismaticCohomology
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import MathlibExt.AlgebraicGeometry.CrystallinePrismaticComparison.Internal.SiteCohomology
import MathlibExt.AlgebraicGeometry.CrystallinePrismaticComparison.Internal.AffineSections

/-!
# The prismatic–de Rham comparison over the crystalline prism

Let `p` be prime, `X` a smooth proper scheme over `F_p` and `D` its given de Rham differential.
The derived reduction modulo `p` of the prismatic cohomology of `X` over the crystalline prism
`(ℤ_p, (p))` is isomorphic in the derived category of `ℤ_p`-modules to the derived global sections
of the de Rham complex given by `D` (`prismaticDeRhamComparison`).

Reference: Bhatt–Scholze, *Prisms and prismatic cohomology*, arXiv:1905.08229, Theorem 1.8(3),
formalized here in the crystalline-prism case.
-/

open MathlibExt.AlgebraicGeometry.DeligneIllusie (sectionAlgebra)

/-!
## Sections of the de Rham complex over affine open subsets

Over an affine open `U` of a scheme `X` over `F_p`, the map from the de Rham complex of the ring of
functions on `U` to sections of the given complex `F_* Ω^•` is a quasi-isomorphism (`drSec_qi`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.PrimeFieldDeRham

namespace MathlibExt.CrystallineComparison.Internal

/-! ### Homogeneous components -/

section Components

variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R]

/-- The homogeneous components of a differential form. -/
private def comp (q : ℕ) : ExteriorAlgebra R Ω[R⁄K] →+ ⋀[R]^q Ω[R⁄K] :=
  AddMonoidHom.mk' (fun x => DirectSum.decompose (fun i : ℕ => ⋀[R]^i Ω[R⁄K]) x q) fun x y => by
    rw [DirectSum.decompose_add]
    rfl

private theorem comp_same {q : ℕ} {x : ExteriorAlgebra R Ω[R⁄K]} (hx : x ∈ ⋀[R]^q Ω[R⁄K]) :
    comp (K := K) q x = ⟨x, hx⟩ :=
  Subtype.ext (DirectSum.decompose_of_mem_same (fun i : ℕ => ⋀[R]^i Ω[R⁄K]) hx)

private theorem comp_ne {q q' : ℕ} {x : ExteriorAlgebra R Ω[R⁄K]} (hx : x ∈ ⋀[R]^q Ω[R⁄K])
    (h : q ≠ q') : comp (K := K) q' x = 0 :=
  Subtype.ext (DirectSum.decompose_of_mem_ne (fun i : ℕ => ⋀[R]^i Ω[R⁄K]) hx h)

/-- Induction on homogeneous components. -/
private theorem comp_induction {P : ExteriorAlgebra R Ω[R⁄K] → Prop} (h0 : P 0)
    (h1 : ∀ (q : ℕ) x, x ∈ ⋀[R]^q Ω[R⁄K] → P x) (h2 : ∀ x y, P x → P y → P (x + y)) (x) : P x :=
  DirectSum.Decomposition.inductionOn (fun i : ℕ => ⋀[R]^i Ω[R⁄K]) h0 (fun {i} m => h1 i m m.2)
    (fun x y hx hy => h2 x y hx hy) x

private theorem eq_zero_of_comp {x : ExteriorAlgebra R Ω[R⁄K]} (h : ∀ q, comp (K := K) q x = 0) :
    x = 0 := by
  apply (DirectSum.decompose (fun i : ℕ => ⋀[R]^i Ω[R⁄K])).injective
  rw [DirectSum.decompose_zero]
  exact DFinsupp.ext h

/-- Components of the differential. -/
private theorem comp_deRham_succ (q : ℕ) (x : ExteriorAlgebra R Ω[R⁄K]) :
    comp (q + 1) (KaehlerDifferential.deRham K R x) =
      KaehlerDifferential.deRhamPow (R := K) (A := R) q (comp q x) := by
  induction x using comp_induction with
  | h0 => rw [map_zero, map_zero, map_zero, map_zero]
  | h1 q' x hx =>
    have h := KaehlerDifferential.deRham_mem_exteriorPower hx
    by_cases hq : q' = q
    · subst hq
      rw [comp_same h, comp_same hx]
      rfl
    · rw [comp_ne h (by omega), comp_ne hx hq, map_zero]
  | h2 x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem comp_deRham_zero (x : ExteriorAlgebra R Ω[R⁄K]) :
    comp 0 (KaehlerDifferential.deRham K R x) = 0 := by
  induction x using comp_induction with
  | h0 => rw [map_zero, map_zero]
  | h1 q' x hx => exact comp_ne (KaehlerDifferential.deRham_mem_exteriorPower hx) (by omega)
  | h2 x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

end Components

/-! ### The de Rham complex -/

section DeRham

variable {p : ℕ} [hp : Fact p.Prime] {X : PrimeFieldScheme p}
  (D : Differential p X)

/-- The map of associated sheaves induced by a map of presheaves of modules. -/
private def shfMap {Y : Scheme.{0}} {P Q : PresheafOfModules.{0} Y.ringCatSheaf.obj} (f : P ⟶ Q) :
    shf P ⟶ shf Q := (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map f

/-- The unit of sheafification is compatible with maps of presheaves of modules. -/
private theorem unitη_map {Y : Scheme.{0}} {P Q : PresheafOfModules.{0} Y.ringCatSheaf.obj}
    (f : P ⟶ Q) (U : Y.Opens) (x : (presMod P).M U) :
    (shfMap f).app U (unitη P U x) = unitη Q U (f.app (op U) x) := by
  have h := (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.naturality f
  exact (congrArg (fun g => (g.app (op U)).hom x) h).symm

/-- Isomorphisms of module sheaves are bijective on sections. -/
private theorem iso_app_bijective {Y : Scheme.{0}} {F G : Y.Modules} (e : F ≅ G) (U : Y.Opens) :
    Function.Bijective (e.inv.app U) :=
  Function.bijective_iff_has_inverse.mpr ⟨e.hom.app U,
    fun x => congrArg (fun f : G ⟶ G => f.app U x) e.inv_hom_id,
    fun x => congrArg (fun f : F ⟶ F => f.app U x) e.hom_inv_id⟩

/-- The terms of the de Rham complex in natural degrees. -/
private def isoQ (q : ℕ) : D.complex.X (Int.ofNat q) ≅ fsh p X q :=
  HomologicalComplex.extendXIso _ ComplexShape.embeddingUpNat (i := q) rfl

private theorem isoQ_d (q : ℕ) : (isoQ D q).inv ≫ D.complex.d (Int.ofNat q) (Int.ofNat (q + 1)) =
    shfMap (D.d q) ≫ (isoQ D (q + 1)).inv := by
  have h : D.complex.d (Int.ofNat q) (Int.ofNat (q + 1)) = (isoQ D q).hom ≫
      shfMap (D.d q) ≫ (isoQ D (q + 1)).inv := by
    refine (HomologicalComplex.extend_d_eq _ ComplexShape.embeddingUpNat (i := q) (j := q + 1)
      rfl rfl).trans ?_
    congr 2
    exact congrArg (PresheafOfModules.sheafification (𝟙 X.left.ringCatSheaf.obj)).map
      (CochainComplex.of_d (X := frobeniusForms p X) (d := D.d) (j := q))
  rw [h, Iso.inv_hom_id_assoc]

private theorem isZero_complex (n : ℤ) (hn : n < 0) : IsZero (D.complex.X n) :=
  HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat _ fun i hi => by
    change (i : ℤ) = n at hi
    omega

variable (U : X.left.Opens)

/-- Differential forms on functions as sections of the de Rham complex. -/
private def formSec (q : ℕ) : letI := sectionAlgebra X U
    ⋀[Γ(X.left, U)]^q Ω[Γ(X.left, U)⁄ZMod p] →+ Γ(D.complex.X (Int.ofNat q), U) :=
  ((isoQ D q).inv.app U).hom.comp (unitη (frobeniusForms p X q) U)

private theorem d_app (q : ℕ) (x : (formsPresheaf p X q).obj (op U)) :
    (D.d q).app (op U) x = deRhamApp p X q (op U) x := by
  have h2 : D = Differential.deRham p X := Differential.eq_deRham p X D
  subst h2
  exact deRhamMap_app_apply p X q (op U) x

private theorem formSec_deRhamApp (q : ℕ) (x : (formsPresheaf p X q).obj (op U)) :
    (D.complex.d (Int.ofNat q) (Int.ofNat (q + 1))).app U (formSec D U q x) =
      formSec D U (q + 1) (deRhamApp p X q (op U) x) := by
  have h1 : (D.complex.d (Int.ofNat q) (Int.ofNat (q + 1))).app U
      ((isoQ D q).inv.app U (unitη (frobeniusForms p X q) U x)) = (isoQ D (q + 1)).inv.app U
        ((shfMap (D.d q)).app U (unitη (frobeniusForms p X q) U x)) :=
    congrArg (fun f : fsh p X q ⟶ D.complex.X (Int.ofNat (q + 1)) =>
      f.app U (unitη (frobeniusForms p X q) U x)) (isoQ_d D q)
  have h3 : (shfMap (D.d q)).app U (unitη (frobeniusForms p X q) U x) =
      unitη (frobeniusForms p X (q + 1)) U (deRhamApp p X q (op U) x) :=
    (unitη_map (D.d q) U x).trans (congrArg _ (d_app D U q x))
  exact h1.trans (congrArg ((isoQ D (q + 1)).inv.app U) h3)

private theorem formSec_d (q : ℕ) : letI := sectionAlgebra X U
    ∀ x : ⋀[Γ(X.left, U)]^q Ω[Γ(X.left, U)⁄ZMod p],
      (D.complex.d (Int.ofNat q) (Int.ofNat (q + 1))).app U (formSec D U q x) =
        formSec D U (q + 1) (KaehlerDifferential.deRhamPow (R := ZMod p) q x) :=
  formSec_deRhamApp D U q

private theorem formSec_bijective (hU : IsAffineOpen U) (q : ℕ) :
    Function.Bijective (formSec D U q) := by
  have h1 : Function.Bijective ((isoQ D q).inv.app U) := iso_app_bijective (isoQ D q) U
  exact h1.comp (forms_bijective p X q hU)

/-- The comparison of the de Rham complex of functions with the sections of the de Rham complex. -/
private def drSecFun : letI := sectionAlgebra X U
    ExteriorAlgebra Γ(X.left, U) Ω[Γ(X.left, U)⁄ZMod p] →+ ∀ n, Γ(D.complex.X n, U) :=
  letI := sectionAlgebra X U
  { toFun := fun x n => match n with
      | Int.ofNat q => formSec D U q (comp q x)
      | Int.negSucc _ => 0
    map_zero' := funext fun n => by
      rcases n with q | q
      · change formSec D U q (comp q 0) = 0
        rw [map_zero, map_zero]
      · rfl
    map_add' := fun x y => funext fun n => by
      rcases n with q | q
      · change formSec D U q (comp q (x + y)) = formSec D U q (comp q x) + formSec D U q (comp q y)
        rw [map_add, map_add]
      · exact (add_zero _).symm }

private theorem formSec_comp_eq_zero (q : ℕ) {k : ℤ} (hk : (q : ℤ) ≠ k) : letI := sectionAlgebra X U
    ∀ x : ExteriorAlgebra Γ(X.left, U) Ω[Γ(X.left, U)⁄ZMod p],
      x ∈ drDeg (ZMod p) Γ(X.left, U) k → formSec D U q (comp q x) = 0 := by
  let _ := sectionAlgebra X U
  intro x hx
  by_cases hk' : 0 ≤ k
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk'
    rw [mem_drDeg_natCast] at hx
    rw [comp_ne hx (fun h => hk (by rw [h])), map_zero]
  · rw [mem_drDeg_neg (not_le.mp hk')] at hx
    rw [hx, map_zero, map_zero]

private theorem formSec_comp_zero : letI := sectionAlgebra X U
    ∀ x : ExteriorAlgebra Γ(X.left, U) Ω[Γ(X.left, U)⁄ZMod p],
      formSec D U 0 (comp 0 (KaehlerDifferential.deRham (ZMod p) Γ(X.left, U) x)) = 0 := by
  let _ := sectionAlgebra X U
  intro x
  rw [comp_deRham_zero, map_zero]

private theorem formSec_comp_succ (q : ℕ) : letI := sectionAlgebra X U
    ∀ x : ExteriorAlgebra Γ(X.left, U) Ω[Γ(X.left, U)⁄ZMod p],
      formSec D U (q + 1) (comp (q + 1) (KaehlerDifferential.deRham (ZMod p) Γ(X.left, U) x)) =
        (D.complex.d (Int.ofNat q) (Int.ofNat (q + 1))).app U (formSec D U q (comp q x)) := by
  let _ := sectionAlgebra X U
  intro x
  rw [formSec_d, comp_deRham_succ]

/-- The comparison as a map of complexes. -/
private def drSec : letI := sectionAlgebra X U
    Gdg.Hom (drC (ZMod p) Γ(X.left, U)) (secZ D.complex U).up :=
  letI := sectionAlgebra X U
  { f := drSecFun D U
    f_mem := fun k x hx n hn => by
      rcases n with q | q
      · exact formSec_comp_eq_zero D U q hn x hx
      · rfl
    f_d := fun x => funext fun n => by
      rcases n with q | q
      · cases q with
        | zero =>
          refine Eq.trans ?_ ((secZ D.complex U).D_apply _ (m := Int.negSucc 0) rfl).symm
          refine Eq.trans ?_
            (map_zero ((secZ D.complex U).d (Int.negSucc 0) (Int.ofNat 0) rfl)).symm
          exact formSec_comp_zero D U x
        | succ q =>
          refine Eq.trans ?_ ((secZ D.complex U).D_apply _ (m := Int.ofNat q) rfl).symm
          exact formSec_comp_succ D U q x
      · refine Eq.trans ?_ ((secZ D.complex U).D_apply _ (m := Int.negSucc (q + 1)) (by omega)).symm
        exact (map_zero
          ((secZ D.complex U).d (Int.negSucc (q + 1)) (Int.negSucc q) (by omega))).symm }

/-- **For a scheme over `F_p` with the given de Rham differential, the comparison from the de Rham
complex of functions on an affine open subset to sections of the sheaf complex is a
quasi-isomorphism.** -/
private theorem drSec_qi (hU : IsAffineOpen U) : (drSec D U).QI := by
  let _ := sectionAlgebra X U
  refine Gdg.Hom.QI.of_bijective ?_ fun k y hy => ?_
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine eq_zero_of_comp fun q => (formSec_bijective D U hU q).1 ?_
    exact (congrFun hx (Int.ofNat q)).trans (map_zero _).symm
  · by_cases hk : 0 ≤ k
    · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      obtain ⟨x, hx⟩ := (formSec_bijective D U hU q).2 (y (Int.ofNat q))
      refine ⟨x.1, mem_drDeg_natCast.mpr x.2, funext fun n => ?_⟩
      by_cases hn : n = (q : ℤ)
      · subst hn
        refine Eq.trans ?_ hx
        change formSec D U q (comp q x.1) = _
        rw [comp_same x.2]
      · refine Eq.trans ?_ (hy n hn).symm
        exact (drSec D U).f_mem q x.1 (mem_drDeg_natCast.mpr x.2) n hn
    · refine ⟨0, zero_mem _, (map_zero _).trans (funext fun n => ?_)⟩
      by_cases hn : n = k
      · subst hn
        have h2 : 𝟙 (D.complex.X n) = 0 := (isZero_complex D n (not_le.mp hk)).eq_of_src _ _
        exact (congrArg (fun f : D.complex.X n ⟶ D.complex.X n => f.app U (y n)) h2).symm
      · exact (hy n hn).symm

end DeRham

end MathlibExt.CrystallineComparison.Internal

end

/-!
## Covers by affine open subsets with étale coordinates

A smooth proper scheme over `F_p` has a finite cover by affine open subsets with étale coordinates
(`exists_chartCover`). On a separated scheme, such a cover defines a `FrameCover`
(`ChartCover.frameCover`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.PrimeFieldDeRham TensorProduct

namespace MathlibExt.CrystallineComparison.Internal

open SiteRings

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Rings with étale coordinates -/

section Reduced

private theorem reduced_aux {A A' R : Type} [CommRing A] [CommRing A'] [CommRing R] [CharP A p]
    [Algebra A A'] [Algebra A R] [Algebra.Etale A R]
    (hinj : Function.Injective (algebraMap A A')) (s : A →+* A')
    (hs : ∀ a, s a ^ p = algebraMap A A' a) (x : R) (hx : x ^ p = 0) : x = 0 := by
  let g : R →+* R ⊗[A] A' := Algebra.TensorProduct.includeLeftRingHom
  let c : A →+* R ⊗[A] A' :=
    (Algebra.TensorProduct.includeRight : A' →ₐ[A] R ⊗[A] A').toRingHom.comp s
  have hc (a : A) : c a ^ p = g (algebraMap A R a) := by
    rw [← map_pow]
    change (Algebra.TensorProduct.includeRight : A' →ₐ[A] R ⊗[A] A') (s (a ^ p)) =
      (Algebra.TensorProduct.includeLeft : R →ₐ[A] R ⊗[A] A') (algebraMap A R a)
    rw [map_pow, hs, AlgHom.commutes, AlgHom.commutes]
  obtain ⟨f, ⟨-, hf⟩, -⟩ := existsUnique_root (p := p) c g hc
  have h1 : g x = 0 := by rw [← hf, ← map_pow, hx, map_zero]
  have h2 : Function.Injective (Algebra.TensorProduct.includeLeft : R →ₐ[A] R ⊗[A] A') :=
    Algebra.TensorProduct.includeLeft_injective hinj
  exact h2 (h1.trans (map_zero _).symm)

/-- In an `F_p`-algebra with étale coordinates, `x ^ p = 0` implies `x = 0`. -/
private theorem reduced_of_isCoord {R : Type} [CommRing R] [Algebra (ZMod p) R] {T : Type}
    {z : T → R} (hz : IsCoord (p := p) z) (x : R) (hx : x ^ p = 0) : x = 0 := by
  let k := MvPolynomial T (ZMod p)
  let i₁ : Algebra k R := (MvPolynomial.aeval z : k →ₐ[ZMod p] R).toRingHom.toAlgebra
  have i₂ : Algebra.Etale k R := hz
  have hF : Function.Injective (frobenius k p) := frobenius_inj k p
  exact @reduced_aux p hp k k R _ _ _ _ (frobenius k p).toAlgebra i₁ i₂ hF (RingHom.id k)
    (fun a => rfl) x hx

end Reduced

/-! ### Covers with coordinates -/

/-- A finite cover by affine open subsets with étale coordinates. -/
private structure ChartCover (p : ℕ) [Fact p.Prime]
    (X : PrimeFieldScheme p) where
  /-- The index set. -/
  I : Type
  [finite : Finite I]
  /-- The open subsets. -/
  U : I → X.left.Opens
  affine : ∀ k, IsAffineOpen (U k)
  cover : ∀ z : X.left, ∃ k, z ∈ U k
  /-- The numbers of coordinates. -/
  n : I → ℕ
  /-- The coordinates. -/
  z : ∀ k, Fin (n k) → Γ(X.left, U k)
  coord : ∀ k, letI := sectionAlgebra X (U k); IsCoord (p := p) (z k)

attribute [instance] ChartCover.finite

section Existence

variable (X : PrimeFieldScheme p)

private theorem isCoord_of_ringHom {R : Type} [CommRing R] [Algebra (ZMod p) R] {T : Type}
    (g : MvPolynomial T (ZMod p) →+* R) (hg : g.Etale) :
    IsCoord (p := p) fun t => g (MvPolynomial.X t) := by
  have h : (MvPolynomial.aeval fun t => g (MvPolynomial.X t) :
      MvPolynomial T (ZMod p) →ₐ[ZMod p] R).toRingHom = g :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun t => MvPolynomial.aeval_X _ _
  rw [IsCoord, h]
  exact hg

/-- Étale coordinates on an affine neighbourhood of a point of a smooth scheme over `F_p`. -/
private theorem exists_chart [Smooth X.hom] (x : X.left) : ∃ (V : X.left.Opens) (_ : IsAffineOpen V)
    (_ : x ∈ V) (n : ℕ) (z : Fin n → Γ(X.left, V)), letI := sectionAlgebra X V; IsCoord (p :=
      p) z := by
  obtain ⟨U, hU, V, hV, hx, e, h⟩ := Smooth.exists_isStandardSmooth X.hom x
  have hs : Subsingleton (Spec (CommRingCat.of (ZMod p))) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum (ZMod p)))
  have hU' : U = ⊤ := top_le_iff.mp fun y _ => by
    rw [Subsingleton.elim y (X.hom x)]
    exact e hx
  subst hU'
  let _ := sectionAlgebra X V
  have h1 : ((scalarMap p X).app (op V)).hom = (X.hom.appLE ⊤ V e).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (ZMod p))).inv.hom := rfl
  have h2 : ((scalarMap p X).app (op V)).hom.IsStandardSmooth := by
    rw [h1]
    exact h.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv
      (Scheme.ΓSpecIso (CommRingCat.of (ZMod p))).symm.commRingCatIsoToRingEquiv).isStandardSmooth
  obtain ⟨n, g, -, hg⟩ := h2.exists_etale_mvPolynomial
  exact ⟨V, hV, hx, n, _, isCoord_of_ringHom g hg⟩

/-- **Every smooth proper scheme over `F_p` admits a finite cover by affine open subsets with finite
systems of étale coordinates.** -/
private theorem exists_chartCover [Smooth X.hom] [IsProper X.hom] : Nonempty (ChartCover p X) := by
  have hc : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  choose V hV hx n z hz using exists_chart X
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X.left))
    (fun x => (V x).isOpen) fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩
  exact ⟨{
    I := t
    U := fun x => V x
    affine := fun x => hV x
    cover := fun y => by
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ y))
      obtain ⟨hxt, hy⟩ := Set.mem_iUnion.mp hx
      exact ⟨⟨x, hxt⟩, hy⟩
    n := fun x => n x
    z := fun x => z x
    coord := fun x => hz x }⟩

end Existence

/-! ### The associated family of framed rings -/

section Geometry

variable {Y : Scheme.{0}}

/-- Maps from an affine scheme into an affine open subset. -/
private theorem exists_ringHom_of_mem {V : Y.Opens} (hV : IsAffineOpen V) {B : Type} [CommRing B]
    (f : Spec (CommRingCat.of B) ⟶ Y) (hf : ∀ y, f y ∈ V) :
    ∃ g : Γ(Y, V) →+* B, pull (R := Γ(Y, V)) g hV.fromSpec = f := by
  have h : Set.range f ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    rintro _ ⟨y, rfl⟩
    exact hf y
  refine ⟨(Spec.preimage (IsOpenImmersion.lift hV.fromSpec f h)).hom, ?_⟩
  rw [pull]
  refine Eq.trans ?_ (IsOpenImmersion.lift_fac hV.fromSpec f h)
  congr 1
  exact Spec.map_preimage _

private theorem mem_of_pull {V : Y.Opens} (hV : IsAffineOpen V) {B : Type} [CommRing B]
    (g : Γ(Y, V) →+* B) (y : Spec (CommRingCat.of B)) :
    pull (R := Γ(Y, V)) g hV.fromSpec y ∈ V := by
  have h : pull (R := Γ(Y, V)) g hV.fromSpec y ∈ Set.range hV.fromSpec := by
    rw [pull, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  rwa [hV.range_fromSpec] at h

private theorem pull_fromSpec_injective {V : Y.Opens} (hV : IsAffineOpen V) {B : Type} [CommRing B]
    {g g' : Γ(Y, V) →+* B}
    (h : pull (R := Γ(Y, V)) g hV.fromSpec = pull (R := Γ(Y, V)) g' hV.fromSpec) : g = g' := by
  rw [pull, pull, cancel_mono] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

/-- Restriction maps between affine open subsets are étale. -/
private theorem etale_rs {V V' : Y.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
    (h : V' ≤ V) : (rs h).Etale := by
  have h1 := HasRingHomProperty.appLE @Etale (𝟙 Y) inferInstance ⟨V, hV⟩ ⟨V', hV'⟩ h
  have h2 : (𝟙 Y : Y ⟶ Y).appLE V V' h = Y.presheaf.map (homOfLE h).op := by
    change (𝟙 Y : Y ⟶ Y).app V ≫ Y.presheaf.map (homOfLE h).op = _
    rw [Scheme.Hom.id_app]
    exact Category.id_comp _
  rwa [h2] at h1

end Geometry

section Restrict

variable {X : PrimeFieldScheme p}

/-- Étale coordinates on an affine open subset restrict to étale coordinates on every smaller affine
open subset. -/
private theorem isCoord_rs {V V' : X.left.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
    (h : V' ≤ V) {T : Type} (z : T → Γ(X.left, V)) (hz : letI := sectionAlgebra X V; IsCoord (p :=
      p) z) :
    letI := sectionAlgebra X V'; IsCoord (p := p) fun t => rs h (z t) := by
  let _ := sectionAlgebra X V
  let _ := sectionAlgebra X V'
  have h1 : (MvPolynomial.aeval fun t => rs h (z t) :
      MvPolynomial T (ZMod p) →ₐ[ZMod p] Γ(X.left, V')).toRingHom =
        (rs h).comp
          (MvPolynomial.aeval z : MvPolynomial T (ZMod p) →ₐ[ZMod p] Γ(X.left, V)).toRingHom :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun t => by
      refine (MvPolynomial.aeval_X _ _).trans ?_
      exact (congrArg (rs h) (MvPolynomial.aeval_X _ _)).symm
  rw [IsCoord, h1]
  exact RingHom.Etale.stableUnderComposition _ _ hz (etale_rs hV hV' h)

end Restrict

namespace ChartCover

variable {X : PrimeFieldScheme p} (c : ChartCover p X)

/-- The index set of all coordinates. -/
private abbrev S : Type := Σ k, Fin (c.n k)

private instance instFintypeI : Fintype c.I := Fintype.ofFinite _

private instance instDecidableEqI : DecidableEq c.I := Classical.decEq _

/-- The family on each chart consisting of its own coordinates and zero entries for the coordinates
indexed by other charts. -/
private def zz (k : c.I) (s : c.S) : Γ(X.left, c.U k) := if h : s.1 = k then h ▸ c.z s.1 s.2 else 0

private theorem zz_same (k : c.I) (t : Fin (c.n k)) : c.zz k ⟨k, t⟩ = c.z k t := dite_eq_left rfl

/-- The coordinates on intersections. -/
private def zW {a : ℕ} (i : Fin (a + 1) → c.I) (s : c.S × Fin (a + 1)) : Γ(X.left, W c.U i) :=
  rs (fun _ hz => (mem_W c.U).mp hz s.2) (c.zz (i s.2) s.1)

private theorem rs_zW {a b : ℕ} (θ : Fin (b + 1) → Fin (a + 1)) (i : Fin (a + 1) → c.I)
    (s : c.S × Fin (b + 1)) : rs (W_le c.U θ i) (c.zW (i ∘ θ) s) = c.zW i (Prod.map id θ s) :=
  rs_rs _ _ _

variable [IsSeparated X.hom]

private theorem affine_W {a : ℕ} (i : Fin (a + 1) → c.I) : IsAffineOpen (W c.U i) := by
  have h : IsSeparated (terminal.from X.left) := by
    rw [Subsingleton.elim (terminal.from X.left) (X.hom ≫ terminal.from _)]
    infer_instance
  exact IsAffineOpen.iInf fun j => c.affine (i j)

private theorem isCoord_W {a : ℕ} (i : Fin (a + 1) → c.I) : letI := sectionAlgebra X (W c.U i);
    IsCoord (p := p) fun t : Fin (c.n (i 0)) => c.zW i (⟨i 0, t⟩, 0) := by
  have h := isCoord_rs (c.affine (i 0)) (c.affine_W i) (fun _ hz => (mem_W c.U).mp hz 0) _
    (c.coord (i 0))
  have h1 : (fun t : Fin (c.n (i 0)) => c.zW i (⟨i 0, t⟩, 0)) = fun t =>
      rs (fun _ hz => (mem_W c.U).mp hz 0 : W c.U i ≤ c.U (i 0)) (c.z (i 0) t) :=
    funext fun t => congrArg (rs _) (c.zz_same (i 0) t)
  rw [h1]
  exact h

private theorem reduced_W {a : ℕ} (i : Fin (a + 1) → c.I) (x : Γ(X.left, W c.U i))
    (hx : x ^ p = 0) : x = 0 :=
  letI := sectionAlgebra X (W c.U i)
  reduced_of_isCoord (c.isCoord_W i) x hx

/-- **The system of reduced framed rings associated to a finite affine open cover with étale
coordinates on a separated scheme over `F_p`.** -/
private def frameSystem : FrameSystem p c.I c.S where
  R i := Γ(X.left, W c.U i)
  alg i := sectionAlgebra X (W c.U i)
  r θ i := rs (W_le c.U θ i)
  r_id _ x := rs_id x
  r_comp _ _ _ x := rs_rs _ _ x
  z i := c.zW i
  r_z θ i s := c.rs_zW θ i s
  reduced i := c.reduced_W i
  framed i := by
    let _ := sectionAlgebra X (W c.U i)
    refine Framed.of_coordinates (c.reduced_W i) (c.zW i)
      (fun t : Fin (c.n (i 0)) => ((⟨i 0, t⟩ : c.S), 0)) (fun t t' h => ?_) (c.isCoord_W i)
    have h1 := congrArg Prod.fst h
    exact eq_of_heq (Sigma.mk.inj h1).2

/-- **The frame cover associated to a finite affine open cover with étale coordinates on a separated
scheme over `F_p`.** -/
private def frameCover : FrameCover p X c.I c.S where
  toFrameSystem := c.frameSystem
  u i := (c.affine_W i).fromSpec
  u_r θ i := (c.affine_W (i ∘ θ)).map_fromSpec (c.affine_W i) (homOfLE (W_le c.U θ i)).op
  u_inj i _ _ _ _ h := pull_fromSpec_injective (c.affine_W i) h
  u_lift i B _ f hf := exists_ringHom_of_mem (c.affine_W i) f fun y => (mem_W c.U).mpr fun j => by
    obtain ⟨g, hg⟩ := hf j
    have h := mem_of_pull (c.affine_W (i ∘ fun _ : Fin (0 + 1) => j)) g y
    have h1 : f y = pull (R := Γ(X.left, W c.U (i ∘ fun _ : Fin (0 + 1) => j))) g
      (c.affine_W (i ∘ fun _ : Fin (0 + 1) => j)).fromSpec y := by rw [← hg]; rfl
    rw [h1]
    exact (mem_W c.U).mp h 0
  u_cover {B} _ f := by
    choose k hk using fun y => c.cover (f y)
    have h1 (y : PrimeSpectrum B) : ∃ b : B, y ∈ PrimeSpectrum.basicOpen b ∧
        ∀ y' ∈ PrimeSpectrum.basicOpen b, f y' ∈ c.U (k y) := by
      obtain ⟨_, ⟨b, rfl⟩, hy, hb⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
          (a := y) (u := (f ⁻¹ᵁ c.U (k y)).1) (hk y) (f ⁻¹ᵁ c.U (k y)).isOpen
      exact ⟨b, hy, fun y' hy' => hb hy'⟩
    choose b hb hb' using h1
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun y => (PrimeSpectrum.basicOpen (b y) : Set (PrimeSpectrum B)))
      (fun y => (PrimeSpectrum.basicOpen (b y)).isOpen) fun y _ => Set.mem_iUnion.mpr ⟨y, hb y⟩
    let e := t.equivFin
    refine ⟨t.card, fun j => b (e.symm j), ?_, fun j => ?_⟩
    · rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff, ← top_le_iff]
      intro y _
      obtain ⟨y', hy'⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ y))
      obtain ⟨hy't, hy'⟩ := Set.mem_iUnion.mp hy'
      exact Opens.mem_iSup.mpr ⟨e ⟨y', hy't⟩, by rwa [e.symm_apply_apply]⟩
    · let y := (e.symm j).1
      refine ⟨fun _ => k y, exists_ringHom_of_mem (c.affine_W _) _ fun y' =>
        (mem_W c.U).mpr fun _ => hb' y _ ?_⟩
      exact (PrimeSpectrum.localization_away_comap_range (Localization.Away (b y)) (b y)).le
        ⟨y', rfl⟩

end ChartCover

end MathlibExt.CrystallineComparison.Internal

end

/-!
## De Rham cohomology as the cohomology of a Čech complex

For a separated scheme over `F_p` with the given de Rham differential and a finite affine open cover
with étale coordinates, de Rham cohomology is additively isomorphic to the cohomology of the total
Čech complex of the de Rham complexes on the intersections (`ChartCover.deRhamEquiv`).
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.PrimeFieldDeRham MathlibExt.AlgebraicGeometry.SectionExt
open MathlibExt.AlgebraicGeometry.CrystallinePrismaticCohomology

namespace MathlibExt.CrystallineComparison.Internal

/-! ### Naturality -/

section Naturality

variable {p : ℕ} [hp : Fact p.Prime]

private theorem comp_drRingHom {R R' : Type} [CommRing R] [CommRing R'] [Algebra (ZMod p) R]
    [Algebra (ZMod p) R'] (f : R →+* R') (q : ℕ) (x : ExteriorAlgebra R Ω[R⁄ZMod p]) :
    comp q (drRingHom (p := p) f x) =
      ExteriorAlgebra.powMapₛₗ q f
        (KaehlerDifferential.mapOfRingSquare (ZMod p) (ZMod p) _ _
          (RingHom.id _) f (Subsingleton.elim _ _)) (comp q x) := by
  induction x using comp_induction with
  | h0 => rw [map_zero, map_zero, map_zero, map_zero]
  | h1 q' x hx =>
    have h : drRingHom (p := p) f x ∈ ⋀[R']^q' Ω[R'⁄ZMod p] :=
      ExteriorAlgebra.mapₛₗ_mem_exteriorPower _ _ _ hx
    by_cases hq : q' = q
    · subst hq
      rw [comp_same h, comp_same hx]
      rfl
    · rw [comp_ne h hq, comp_ne hx hq, map_zero]
  | h2 x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- For a fixed ring map `f`, two `f`-semilinear maps from the module of Kähler differentials of an
`F_p`-algebra over `F_p` agree if they agree on all exact differentials. -/
private theorem semilinear_ext {R R' N : Type} [CommRing R] [CommRing R'] [Algebra (ZMod p) R]
    [AddCommGroup N] [Module R' N] {f : R →+* R'} {u v : Ω[R⁄ZMod p] →ₛₗ[f] N}
    (h : ∀ r, u (KaehlerDifferential.D (ZMod p) R r) = v (KaehlerDifferential.D (ZMod p) R r)) :
    u = v := by
  refine LinearMap.ext fun ω => ?_
  induction ω using KaehlerDifferential.DeRham.induction_D (ZMod p) R with
  | D b => exact h b
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul a x hx => rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, hx]

variable {X : PrimeFieldScheme p}
  (D : Differential p X) {U V : X.left.Opens} (h : V ≤ U)

private theorem omegaMap_rs : letI := sectionAlgebra X U; letI := sectionAlgebra X V
    KaehlerDifferential.mapOfRingSquare (ZMod p) (ZMod p) _ _
          (RingHom.id _) (rs h) (Subsingleton.elim _ _) =
      (differentials p X).restrictₛₗ (homOfLE h).op := by
  let _ := sectionAlgebra X U
  let _ := sectionAlgebra X V
  exact semilinear_ext fun b => (KaehlerDifferential.mapOfRingSquare_D
    (ZMod p) (ZMod p) _ _ (RingHom.id _) (rs h) (Subsingleton.elim _ _) b).trans
    (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
      (scalarMap p X) (homOfLE h).op b).symm

private theorem formSec_res (q : ℕ) : letI := sectionAlgebra X U; letI := sectionAlgebra X V
    ∀ x : ⋀[Γ(X.left, U)]^q Ω[Γ(X.left, U)⁄ZMod p],
      formSec D V q (ExteriorAlgebra.powMapₛₗ q (rs h)
        (KaehlerDifferential.mapOfRingSquare (ZMod p) (ZMod p) _ _
          (RingHom.id _) (rs h) (Subsingleton.elim _ _)) x) =
        (secMod (D.complex.X (Int.ofNat q))).res h (formSec D U q x) := by
  let _ := sectionAlgebra X U
  let _ := sectionAlgebra X V
  intro x
  rw [omegaMap_rs h]
  have h2 : unitη (frobeniusForms p X q) V ((presMod (frobeniusForms p X q)).res h x) =
      (secMod (fsh p X q)).res h (unitη (frobeniusForms p X q) U x) :=
    (toSheafMod (frobeniusForms p X q)).η_res h x
  refine (congrArg ((isoQ D q).inv.app V) h2).trans ?_
  exact NatTrans.naturality_apply (isoQ D q).inv.mapPresheaf (homOfLE h).op
    (unitη (frobeniusForms p X q) U x)

/-- The comparison with sections is compatible with restriction. -/
private theorem drSec_res : letI := sectionAlgebra X U; letI := sectionAlgebra X V
    ∀ x : ExteriorAlgebra Γ(X.left, U) Ω[Γ(X.left, U)⁄ZMod p],
      (drSec D V).f ((drMap (p := p) (rs h)).f x) =
        (secRes D.complex h).up.f ((drSec D U).f x) := by
  let _ := sectionAlgebra X U
  let _ := sectionAlgebra X V
  intro x
  funext n
  rcases n with q | q
  · exact (congrArg (formSec D V q) (comp_drRingHom (rs h) q x)).trans
      (formSec_res D h q (comp q x))
  · exact (map_zero ((secMod (D.complex.X (Int.negSucc q))).res h)).symm

end Naturality

/-! ### Complexes of modules -/

section Module

variable {R : Type} [CommRing R]

/-- The complex of groups underlying a complex of modules. -/
private def ZCx.ofModule (K : CochainComplex (ModuleCat.{u} R) ℤ) : ZCx.{u} where
  M n := K.X n
  d m n _ := (K.d m n).hom.toAddMonoidHom
  d_d m n l _ _ x := congrArg (fun f : K.X m ⟶ K.X l => f x) (K.d_comp_d m n l)

/-- Termwise additive equivalences between a complex of groups and a complex of modules that commute
with the differentials give additively isomorphic cohomology groups. -/
private theorem ZCx.nonempty_equiv (K : ZCx.{v}) (L : CochainComplex (ModuleCat.{u} R) ℤ)
    (e : ∀ n, K.M n ≃+ L.X n)
    (he : ∀ (m n : ℤ) (h : m + 1 = n) (x : K.M m), L.d m n (e m x) = e n (K.d m n h x)) (n : ℤ) :
    Nonempty (K.up.Coh n ≃+ PrincipalIdealFormality.Coh L n) := by
  let e' (n : ℤ) : K.up.M →+ L.X n := (e n).toAddMonoidHom.comp (Pi.evalAddMonoidHom K.M n)
  refine ⟨AddEquiv.ofBijective _ (NCx.cohMap_bijective K.up L e' (fun m n h y _ => ?_)
    (fun n y hy h => ?_) (fun n x => ?_) n)⟩
  · refine (he m n h (y m)).trans (congrArg (e n) ?_)
    exact (K.D_apply y h).symm
  · funext m
    by_cases hm : m = n
    · subst hm
      exact (e m).injective (h.trans (map_zero (e m)).symm)
    · exact hy m hm
  · refine ⟨Pi.single n ((e n).symm x), fun _ hj => Pi.single_eq_of_ne hj _, ?_⟩
    exact (congrArg (e n) (Pi.single_eq_same _ _)).trans ((e n).apply_symm_apply x)

/-- The homology of a complex of modules in terms of cocycles. -/
private def homologyEquiv (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    K.homology n ≃+ PrincipalIdealFormality.Coh K n := by
  let e := (K.homologyIsoSc' (n - 1) n (n + 1) (by simp) (by simp)) ≪≫
    (K.sc' (n - 1) n (n + 1)).moduleCatHomologyIso
  refine e.toLinearEquiv.toAddEquiv.trans (Submodule.quotEquivOfEq _ _ ?_).toAddEquiv
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩

/-- Complexes of modules isomorphic in the derived category have additively isomorphic cohomology.
-/
private theorem nonempty_coh_equiv [HasDerivedCategory (ModuleCat.{u} R)]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    (e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L) (n : ℤ) :
    Nonempty (PrincipalIdealFormality.Coh K n ≃+
      PrincipalIdealFormality.Coh L n) := by
  let h := DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n
  let i : K.homology n ≅ L.homology n :=
    (h.app K).symm ≪≫ (DerivedCategory.homologyFunctor _ n).mapIso e ≪≫ h.app L
  exact ⟨(homologyEquiv K n).symm.trans (i.toLinearEquiv.toAddEquiv.trans (homologyEquiv L n))⟩

end Module

/-! ### Maps of Čech complexes -/

section Cech

variable {Y : Scheme.{0}} {I : Type} (U : I → Y.Opens)

/-- The map of Čech complexes induced by a map of complexes of sheaves. -/
private def secCgMap {J J' : CochainComplex Y.Modules ℤ} (φ : J ⟶ J') :
    Gdg.Cg.Map (cechCg U J) (cechCg U J') where
  φ i := (secHom φ (W U i)).up
  φ_m θ i x := funext fun n =>
    NatTrans.naturality_apply (φ.f n).mapPresheaf (homOfLE (W_le U θ i)).op (x n)

private theorem acy_of_iso {F G : Y.Modules} (e : F ≅ G) {V : Y.Opens} (h : acy V G) : acy V F := by
  intro n hn x
  rw [← x.comp_mk₀_id, ← e.hom_inv_id, ← Abelian.Ext.mk₀_comp_mk₀,
    ← Abelian.Ext.comp_assoc_of_third_deg_zero, h n hn (x.comp _ (add_zero n)),
    Abelian.Ext.zero_comp]

private theorem acy_of_isZero {F : Y.Modules} (h : IsZero F) (V : Y.Opens) : acy V F := by
  intro n _ x
  rw [← x.comp_mk₀_id, h.eq_of_src (𝟙 F) 0, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]

private theorem acy_of_injective (F : Y.Modules) [Injective F] (V : Y.Opens) : acy V F := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact van_injective m V F

end Cech

/-! ### De Rham cohomology -/

section DeRham

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [hp : Fact p.Prime]
  {X : PrimeFieldScheme p} (D : Differential p X)

/-- For a scheme over `F_p` with the given differential, each term of the de Rham complex is
acyclic over affine opens. -/
private theorem acy_complex {V : X.left.Opens} (hV : IsAffineOpen V) (n : ℤ) :
    acy V (D.complex.X n) := by
  rcases n with q | q
  · exact acy_of_iso (isoQ D q) (forms_acy p X q hV)
  · exact acy_of_isZero (isZero_complex D _ (Int.negSucc_lt_zero q)) V

/-- For a scheme over `F_p` with the given differential, the de Rham complex admits a
quasi-isomorphism to a termwise injective complex vanishing in negative degrees whose prime-field
global sections represent `deRhamFp p X D`. -/
private theorem exists_resolution : ∃ (J : CochainComplex X.left.Modules ℤ) (φ : D.complex ⟶ J),
    QuasiIso φ ∧ (∀ n, Injective (J.X n)) ∧ (∀ n, n < 0 → IsZero (J.X n)) ∧
      Nonempty (deRhamFp p X D ≅
        DerivedCategory.Q.obj (((fpSections p X).mapHomologicalComplex _).obj J)) := by
  have hK : (deRhamPlus p X D).obj.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun n hn => isZero_complex D n hn
  obtain ⟨L, hL, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective (deRhamPlus p X D) 0
  let J := (InjectiveObject.ι X.left.Modules).mapCochainComplexPlus.obj L
  let F := fpSections p X
  have h1 : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) i hi
  have h2 : IsIso (F.rightDerivedFunctorPlusUnit.app J) := inferInstance
  refine ⟨J.obj, i.hom, hi, fun n => (L.obj.X n).property, fun n hn => ?_, ⟨?_⟩⟩
  · exact (InjectiveObject.ι X.left.Modules).map_isZero
      ((CochainComplex.isStrictlyGE_iff L.obj 0).mp hL n hn)
  · exact DerivedCategory.Plus.ι.mapIso (F.rightDerivedFunctorPlus.mapIso
      (asIso (DerivedCategory.Plus.Q.map i)) ≪≫
        (asIso (F.rightDerivedFunctorPlusUnit.app J)).symm) ≪≫
          (DerivedCategory.Plus.QCompιIso (ModuleCat.{1} (ZMod p))).app
            (F.mapCochainComplexPlus.obj J)

namespace ChartCover

variable (c : ChartCover p X) [IsSeparated X.hom]

/-- For a finite affine open cover with étale coordinates on a separated scheme over `F_p`, the
comparison from the de Rham complexes of the rings of functions on intersections to sections of the
given de Rham complex. -/
private def drCgMap : Gdg.Cg.Map c.frameSystem.dR (cechCg c.U D.complex) where
  φ i := drSec D (W c.U i)
  φ_m θ i x := drSec_res D (W_le c.U θ i) x

/-- **For a separated scheme over `F_p` with the given de Rham differential and a finite affine open
cover with étale coordinates, de Rham cohomology in each integer degree is additively isomorphic to
the cohomology of the total Čech complex of the de Rham complexes of the intersection rings.** -/
private theorem deRhamEquiv (n : ℤ) :
    Nonempty (PrincipalIdealFormality.Coh (((ModuleCat.restrictScalars
      (PadicInt.toZMod : ℤ_[p] →+* ZMod p)).mapHomologicalComplex _).obj
        (DerivedCategory.Q.objPreimage (deRhamFp p X D))) n ≃+
          c.frameSystem.dR.seq.tot.Coh n) := by
  obtain ⟨J, φ, hφ, hJ, hJ0, ⟨e⟩⟩ := exists_resolution D
  let M := DerivedCategory.Q.objPreimage (deRhamFp p X D)
  let N := ((fpSections p X).mapHomologicalComplex (ComplexShape.up ℤ)).obj J
  obtain ⟨e1⟩ := ZCx.nonempty_equiv (ZCx.ofModule M) (((ModuleCat.restrictScalars
    (PadicInt.toZMod : ℤ_[p] →+* ZMod p)).mapHomologicalComplex _).obj M)
      (fun n => AddEquiv.refl (M.X n)) (fun _ _ _ _ => rfl) n
  obtain ⟨e2⟩ := ZCx.nonempty_equiv (ZCx.ofModule M) M
    (fun n => AddEquiv.refl (M.X n)) (fun _ _ _ _ => rfl) n
  obtain ⟨e3⟩ := nonempty_coh_equiv (DerivedCategory.Q.objObjPreimageIso (deRhamFp p X D) ≪≫ e) n
  obtain ⟨e4⟩ := ZCx.nonempty_equiv (secZ J ⊤) N (fun n => AddEquiv.ulift.symm)
    (fun _ _ _ _ => rfl) n
  obtain ⟨ψ, hψ⟩ := exists_globalSections c.U J c.cover hJ hJ0
  have h5 : (secCgMap c.U φ).seq.tot.QI := (secCgMap c.U φ).qi fun i => secHom_qi φ hφ 0
    (isZero_complex D) hJ0 _ (acy_complex D (c.affine_W i)) fun n => acy_of_injective (J.X n) _
  have h6 : (c.drCgMap D).seq.tot.QI := (c.drCgMap D).qi fun i => drSec_qi D _ (c.affine_W i)
  exact ⟨e1.symm.trans (e2.trans (e3.trans (e4.symm.trans ((hψ.equiv _ n).trans
    ((h5.equiv _ n).symm.trans (h6.equiv _ n).symm)))))⟩

end ChartCover

end DeRham

end MathlibExt.CrystallineComparison.Internal

end

/-! ## The comparison -/

noncomputable section

namespace WantedExt.AlgebraicGeometry.CrystallinePrismaticComparison

open MathlibExt.CrystallineComparison.Internal
open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CrystallinePrismaticSite
open MathlibExt.AlgebraicGeometry.CrystallinePrismaticCohomology

attribute [local instance] HasDerivedCategory.standard

/-- For prime `p`, an additive isomorphism of modules over the `p`-adic integers whose target is
killed by `p` yields a `ℤ_p`-linear isomorphism. -/
private theorem nonempty_linearEquiv {p : ℕ} [Fact p.Prime] {A B : Type 1} [AddCommGroup A]
    [Module ℤ_[p] A] [AddCommGroup B] [Module ℤ_[p] B] (e : A ≃+ B)
    (hB : ∀ b : B, (p : ℤ_[p]) • b = 0) : Nonempty (A ≃ₗ[ℤ_[p]] B) := by
  have hA (a : A) : (p : ℤ_[p]) • a = 0 := by
    apply e.injective
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, map_zero, ← Nat.cast_smul_eq_nsmul ℤ_[p], hB]
  refine ⟨{ e with map_smul' := fun r a => ?_ }⟩
  obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range r
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hn
  obtain ⟨s, hs⟩ := hn
  obtain rfl : r = n + s * p := by rw [hs, add_sub_cancel]
  change e ((n + s * p : ℤ_[p]) • a) = (n + s * p : ℤ_[p]) • e a
  rw [add_smul, add_smul, mul_smul, mul_smul, hA, hB, smul_zero, smul_zero, add_zero, add_zero,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

/-- **The prismatic–de Rham comparison over the crystalline prism.** Let $p$ be a prime, $X$ a
smooth proper $\mathbb{F}_p$-scheme and $D$ the de Rham differential on $F_* \Omega^\bullet_X$
(`PrimeFieldDeRham.Differential`). Then the derived reduction mod $p$ (the cone of multiplication by
$p$) of the prismatic cohomology of $X$ over $(\mathbb{Z}_p, (p))$ is isomorphic, in the derived
category of $\mathbb{Z}_p$-modules, to the derived global sections of the de Rham complex of $X$
over $\mathbb{F}_p$ given by $D$, viewed as $\mathbb{Z}_p$-modules (Bhatt–Scholze, Theorem
1.8(3)). -/
public theorem prismaticDeRhamComparison
    (p : ℕ) [Fact p.Prime] (X : PrimeFieldScheme p)
    [IsProper X.hom] [Smooth X.hom]
    (D : MathlibExt.AlgebraicGeometry.PrimeFieldDeRham.Differential p X) :
    Nonempty (specialization p X ≅ deRham p X D) := by
  obtain ⟨c⟩ := exists_chartCover X
  have h (n : ℤ) : Nonempty (PrincipalIdealFormality.Coh
      (CochainComplex.mappingCone ((p : ℤ_[p]) • 𝟙 (complex p X))) n ≃ₗ[ℤ_[p]]
        PrincipalIdealFormality.Coh (((ModuleCat.restrictScalars
          (PadicInt.toZMod : ℤ_[p] →+* ZMod p)).mapHomologicalComplex _).obj
            (DerivedCategory.Q.objPreimage (deRhamFp p X D))) n) := by
    obtain ⟨e₁⟩ := c.frameCover.siteEquiv n
    obtain ⟨e₂⟩ := c.deRhamEquiv D n
    refine nonempty_linearEquiv (e₁.trans ((c.frameSystem.equiv n).trans e₂.symm)) fun b => ?_
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have hb : (p : ℤ_[p]) • b = 0 := Subtype.ext (by
      change (PadicInt.toZMod (p : ℤ_[p]) : ZMod p) •
        (show (DerivedCategory.Q.objPreimage (deRhamFp p X D)).X n from b.1) = 0
      rw [map_natCast, ZMod.natCast_self, zero_smul])
    rw [← Submodule.Quotient.mk_smul, hb, Submodule.Quotient.mk_zero]
  exact PrincipalIdealFormality.nonempty_iso_of_equiv fun n => (h n).some

end WantedExt.AlgebraicGeometry.CrystallinePrismaticComparison

end
