/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BrauerEvaluation
import Mathlib.Algebra.Group.Pi.Units
import MathlibExt.FieldTheory.Galois.TensorProductDecomposition

/-!
# Units in the Čech nerve of a finite Galois chart

Use the first projection to give the ring of sections its algebra structure.
The remaining projections index the factors by relative automorphisms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct Simplicial

namespace AlgebraicGeometry.BrauerEvaluation

open BrauerCoefficients

variable {K : Type} [Field K]

section Coordinates

open Algebra.TensorProduct

variable (K) (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]

private abbrev Coord (n : ℕ) := (Fin n → Gal(E/K)) → E

private def step (n : ℕ) : E ⊗[K] Coord K E n ≃ₐ[K] Coord K E (n + 1) := by
  classical
  let e : ((Fin n → Gal(E/K)) → Gal(E/K) → E) ≃ₐ[K] Coord K E (n + 1) :=
    { toFun := fun f t => f (Fin.tail t) (t 0)
      invFun := fun f t g => f (Fin.cons g t)
      left_inv := by intro f; funext t g; simp
      right_inv := by intro f; funext t; simp
      map_mul' := by intros; rfl
      map_add' := by intros; rfl
      commutes' := by intros; rfl }
  exact (piRight K K E (fun _ : Fin n → Gal(E/K) => E)).trans
    ((AlgEquiv.piCongrRight fun _ => (Algebra.TensorProduct.comm K E E).trans
      ((finiteGaloisTensorProductEquiv K E).restrictScalars K)).trans e)

variable {K E} {R : Type} [CommRing R] [Algebra K R]

private lemma coordinates (n : ℕ) (a : E →ₐ[K] R) (b : Fin n → E →ₐ[K] R) :
    ∃! φ : Coord K E n →ₐ[K] R, (∀ x, φ (fun _ => x) = a x) ∧
      ∀ i x, φ (fun t => t i x) = b i x := by
  classical
  induction n with
  | zero =>
    refine ⟨a.comp (Pi.evalAlgHom K _ (fun i => Fin.elim0 i)), ⟨fun _ => rfl,
      fun i => Fin.elim0 i⟩, ?_⟩
    intro ψ h
    apply AlgHom.ext
    intro f
    rw [AlgHom.comp_apply, ← h.1]
    congr 1
    funext t
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    obtain ⟨φ, ⟨ha, hb⟩, hu⟩ := ih (Fin.tail b)
    let e := step K E n
    have h₁ (x : E) : e (x ⊗ₜ[K] 1) = fun t => t 0 x := by
      funext t
      simpa only [Pi.one_apply, one_mul] using!
        finiteGaloisTensorProductEquiv_tmul K E 1 x (t 0)
    have h₂ (f : Coord K E n) : e (1 ⊗ₜ[K] f) = fun t => f (Fin.tail t) := by
      funext t
      simpa only [map_one, mul_one] using!
        finiteGaloisTensorProductEquiv_tmul K E (f (Fin.tail t)) 1 (t 0)
    let l := lift (b 0) φ (fun _ _ => Commute.all _ _)
    refine ⟨l.comp e.symm.toAlgHom, ⟨?_, ?_⟩, ?_⟩
    · intro x
      rw [← h₂ (fun _ => x)]
      simp [l, ha]
    · intro i x
      cases i using Fin.cases with
      | zero =>
        rw [← h₁ x]
        simp [l]
      | succ i =>
        rw [show (fun t : Fin (n + 1) → Gal(E/K) => t i.succ x) =
          e (1 ⊗ₜ[K] (fun t => t i x)) from (h₂ (fun t => t i x)).symm]
        simp [l, hb, Fin.tail]
    · rintro ψ ⟨hψ, hψ'⟩
      have eq : ψ.comp e.toAlgHom = l := by
        apply Algebra.TensorProduct.ext
        · apply AlgHom.ext
          intro x
          change ψ (e (x ⊗ₜ[K] 1)) = l (x ⊗ₜ[K] 1)
          rw [h₁, hψ']
          simp [l]
        · have hh : (ψ.comp e.toAlgHom).comp includeRight = φ := by
            apply hu
            constructor
            · intro x
              change ψ (e (1 ⊗ₜ[K] (fun _ => x))) = _
              rw [h₂, hψ]
            · intro i x
              change ψ (e (1 ⊗ₜ[K] (fun t => t i x))) = _
              rw [h₂]
              exact hψ' i.succ x
          apply AlgHom.ext
          intro f
          change (ψ.comp e.toAlgHom).comp includeRight f = l (1 ⊗ₜ[K] f)
          rw [hh]
          simp [l]
      apply AlgHom.ext
      intro f
      change ψ f = l (e.symm f)
      rw [← eq, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]

end Coordinates

variable (P : GaloisCechChart K) (n : ℕ)

set_option backward.isDefEq.respectTransparency false

private abbrev arrows (_ : Fin (n + 1)) := (galoisCover P).hom

private def factor (i : Fin (n + 1)) :
    CommRingCat.of P.E ⟶ CommRingCat.of (Coord K P.E n) :=
  CommRingCat.ofHom (AlgHom.pi fun t : Fin n → Gal(P.E/K) =>
    (Fin.cons (α := fun _ => Gal(P.E/K)) 1 t i).toAlgHom).toRingHom

private lemma fromProduct {R : CommRingCat} (k : CommRingCat.of K ⟶ R)
    (f : Fin (n + 1) → (CommRingCat.of P.E ⟶ R))
    (hf : ∀ i, CommRingCat.ofHom (algebraMap K P.E) ≫ f i = k) :
    ∃! φ : CommRingCat.of (Coord K P.E n) ⟶ R, ∀ i, factor P n i ≫ φ = f i := by
  let := k.hom.toAlgebra
  let a (i : Fin (n + 1)) : P.E →ₐ[K] R :=
    { (f i).hom with commutes' := fun x => DFunLike.congr_fun (congrArg
        CommRingCat.Hom.hom (hf i)) x }
  obtain ⟨φ, ⟨h₁, h₂⟩, hu⟩ := coordinates n (a 0) (Fin.tail a)
  refine ⟨CommRingCat.ofHom φ.toRingHom, ?_, ?_⟩
  · intro i
    ext x
    cases i using Fin.cases with
    | zero => exact h₁ x
    | succ i => exact h₂ i x
  · intro ψ hψ
    let l : Coord K P.E n →ₐ[K] R :=
      { ψ.hom with
        commutes' := fun x => by
          have h := congrArg CommRingCat.Hom.hom (hψ 0)
          exact (DFunLike.congr_fun h (algebraMap K P.E x)).trans ((a 0).commutes x) }
    have e : l = φ := by
      apply hu
      exact ⟨fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hψ 0)) x,
        fun i x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hψ i.succ)) x⟩
    exact congrArg (fun m : Coord K P.E n →ₐ[K] R => CommRingCat.ofHom m.toRingHom) e

private def chartMap : Spec (.of (Coord K P.E n)) ⟶ cechTerm P n :=
  WidePullback.lift (Spec.map (CommRingCat.ofHom (algebraMap K (Coord K P.E n))))
    (fun i => Spec.map (factor P n i)) (by
      intro i
      change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K P.E)) = _
      rw [← Spec.map_comp]
      congr 1
      ext x : 2; funext t
      exact (Fin.cons (α := fun _ => Gal(P.E/K)) 1 t i).commutes x)

/-- The projection formula for the product chart is `WidePullback.lift_π` for the
family of ring maps `factor` indexed by the vertices. -/
private lemma chartMap_π (i : Fin (n + 1)) :
    chartMap P n ≫ WidePullback.π (arrows P n) i = Spec.map (factor P n i) :=
  WidePullback.lift_π _ _ _ _ _

/-- For this nonempty family the base component of `WidePullback.hom_ext`
follows from the zeroth projection. -/
private lemma projections_ext {X : Scheme.{0}} {f g : X ⟶ cechTerm P n}
    (h : ∀ i, f ≫ WidePullback.π (arrows P n) i = g ≫ WidePullback.π (arrows P n) i) :
    f = g := by
  apply WidePullback.hom_ext _ _ _ h
  rw [← WidePullback.π_arrow _ 0, ← Category.assoc, h, Category.assoc]

private lemma chartMap_split :
    ∃ r : cechTerm P n ⟶ Spec (.of (Coord K P.E n)), r ≫ chartMap P n = 𝟙 _ := by
  let k := (Scheme.ΓSpecIso (.of K)).inv ≫ (WidePullback.base (arrows P n)).appTop
  let f (i) := (Scheme.ΓSpecIso (.of P.E)).inv ≫ (WidePullback.π (arrows P n) i).appTop
  have hf (i) : CommRingCat.ofHom (algebraMap K P.E) ≫ f i = k := by
    dsimp only [f, k]
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop]
    change _ ≫ (WidePullback.π (arrows P n) i ≫ arrows P n i).appTop = _
    rw [WidePullback.π_arrow]
  obtain ⟨φ, hφ, -⟩ := fromProduct P n k f hf
  refine ⟨(ΓSpec.adjunction.homEquiv (cechTerm P n) _) φ.op, ?_⟩
  apply projections_ext
  intro i
  rw [Category.assoc, chartMap_π, Category.id_comp]
  apply ext_to_Spec
  change _ ≫ Scheme.Hom.appTop (_ ≫ _) = _
  rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc,
    ΓSpecIso_inv_ΓSpec_adjunction_homEquiv]
  exact hφ i

private instance chartMap_iso : IsIso (chartMap P n) := by
  obtain ⟨r, hr⟩ := chartMap_split P n
  refine ⟨r, ?_, hr⟩
  let f := Spec.preimage (chartMap P n ≫ r)
  have hf (i) : factor P n i ≫ f = factor P n i := by
    apply Spec.map_injective
    rw [Spec.map_comp, show Spec.map f = _ from Spec.map_preimage (chartMap P n ≫ r),
      ← chartMap_π, Category.assoc, ← Category.assoc r, hr, Category.id_comp]
  have hk (i) : CommRingCat.ofHom (algebraMap K P.E) ≫ factor P n i =
      CommRingCat.ofHom (algebraMap K (Coord K P.E n)) := by
    ext x : 2; funext t
    exact (Fin.cons (α := fun _ => Gal(P.E/K)) 1 t i).commutes x
  have h := (fromProduct P n _ _ hk).unique hf (y₂ := 𝟙 _) (fun i => Category.comp_id _)
  rw [← Spec.map_preimage (chartMap P n ≫ r), show Spec.preimage _ = _ from h, Spec.map_id]

/-- For a finite Galois chart of a field, the additive group of units on its actual
degree `n` Čech term is the product of the field units indexed by `n` relative
automorphisms. The first projection is the scalar map. -/
public def cechUnitsEquiv :
    unitsPresheaf.obj (op (cechTerm P n)) ≃+ Additive ((Fin n → Gal(P.E/K)) → P.Eˣ) :=
  let e := Scheme.Γ.mapIso (asIso (chartMap P n)).op ≪≫ Scheme.ΓSpecIso _
  ((Units.mapEquiv e.commRingCatIsoToRingEquiv.toMulEquiv).trans
    MulEquiv.piUnits).toAdditive

variable (g : Fin (n + 1) → Field.absoluteGaloisGroup K)
  (t : Fin n → Gal(P.E/K))

private def evalTuple : CommRingCat.of (Coord K P.E n) ⟶ CommRingCat.of (SeparableClosure K) :=
  CommRingCat.ofHom ((sepAutomorphism (g 0)).toRingHom.comp
    (P.E.val.toRingHom.comp (Pi.evalRingHom _ t)))

private lemma point_factors
    (ht : ∀ i x, sepAutomorphism (g 0) (P.E.val (t i x)) =
      sepAutomorphism (g i.succ) (P.E.val x)) :
    cechGeometricPoint P n g = Spec.map (evalTuple P n g t) ≫ chartMap P n := by
  apply projections_ext
  intro i
  rw [Category.assoc, chartMap_π, ← Spec.map_comp]
  unfold cechGeometricPoint
  rw [WidePullback.lift_π]
  congr 1
  ext x : 2
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact (ht i x).symm

/-- Evaluation of a unit on degree `n` of a finite Galois chart at an absolute Galois
tuple `g` selects the coordinate `t` whenever its entries act on the chart field as
`g₀⁻¹ gᵢ₊₁`. The first automorphism then acts on this coordinate in the separable closure. -/
public theorem unitPointValue_coordinates
    (ht : ∀ i x, sepAutomorphism (g 0) (P.E.val (t i x)) =
      sepAutomorphism (g i.succ) (P.E.val x))
    (s : unitsPresheaf.obj (op (cechTerm P n))) :
    (unitPointValue (cechGeometricPoint P n g) s).toMul.val =
      sepAutomorphism (g 0) (P.E.val (((cechUnitsEquiv P n s).toMul t).val)) := by
  rw [point_factors P n g t ht]
  change ((Spec.map (evalTuple P n g t) ≫ chartMap P n).appTop ≫
    (Scheme.ΓSpecIso _).hom).hom s.toMul.val = _
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]
  rfl

/-- The actual geometric points of a finite Galois chart over a field jointly detect
equality of units in each Čech degree `n`. -/
public theorem cechUnits_ext {s s' : unitsPresheaf.obj (op (cechTerm P n))}
    (h : ∀ g, unitPointValue (cechGeometricPoint P n g) s =
      unitPointValue (cechGeometricPoint P n g) s') : s = s' := by
  apply (cechUnitsEquiv P n).injective
  apply Additive.toMul.injective
  funext t
  apply Units.ext
  apply P.E.val.injective
  have hs : ∀ i, ∃ a : Field.absoluteGaloisGroup K,
      ∀ x, sepAutomorphism a (P.E.val x) = P.E.val (t i x) := by
    intro i
    obtain ⟨b, hb⟩ := AlgEquiv.restrictNormalHom_surjective (SeparableClosure K) (t i)
    obtain ⟨a, ha⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K) b
    refine ⟨a, fun x => ?_⟩
    rw [← hb, ← ha]
    apply Subtype.ext
    exact (a.restrictNormal_commutes (SeparableClosure K) (P.E.val x)).symm.trans
      (congrArg (algebraMap (SeparableClosure K) (AlgebraicClosure K))
        ((a.restrictNormal (SeparableClosure K)).restrictNormal_commutes P.E x).symm)
  choose a ha using hs
  let gs := Fin.cons (α := fun _ => Field.absoluteGaloisGroup K) 1 a
  have ht (i) (x) : sepAutomorphism (gs 0) (P.E.val (t i x)) =
      sepAutomorphism (gs i.succ) (P.E.val x) := (ha i x).symm
  exact (unitPointValue_coordinates P n gs t ht s).symm.trans
    ((congrArg (fun z : SepUnits K => z.toMul.val) (h gs)).trans
      (unitPointValue_coordinates P n gs t ht s'))

end AlgebraicGeometry.BrauerEvaluation
