/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ToricOperationalChow
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MonoidAlgebra.Ideal
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Algebraic.Integral
import MathlibExt.AlgebraicGeometry.VanishingIdeal
import MathlibExt.RingTheory.KrullDimTranscendenceDegree

/-!
# Orbit closures from the character ideals of a fan

The prime monomial ideal on the cone’s own chart gives a point of the realization. Its reduced
closure restricts on a containing chart to the corresponding prime ideal. A proper face chart
cannot contain the point: surjectivity on local rings would make every exponent in the smaller
cone’s dual nonnegative on the larger cone, contrary to their perpendicular lattice ranks.
The dimension follows by embedding each nonempty chart quotient in the group algebra of the
perpendicular lattice; the cone’s own chart realizes the whole group algebra.

Sources: Cox, Little and Schenck, *Toric Varieties*, §3.2 (the orbit-cone correspondence).
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.ToricOperationalChowWanted

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry TopologicalSpace Topology
open IntegerSchemeChow Submodule Module
open MathlibExt.AlgebraicGeometry.FiniteToricCoordinates
open MathlibExt.AlgebraicGeometry.ToricOperationalChow
open scoped nonZeroDivisors

variable {n : ℕ} {σ τ : Cone n}

/-! ## The perpendicular character lattice -/

private def perpendicular (σ : Cone n) : Submodule ℤ (Lattice n) where
  carrier := {u | ∀ x ∈ σ, character n u x = 0}
  zero_mem' := by simp [character]
  add_mem' := by
    intro u v hu hv x hx
    simpa [character, add_mul, Finset.sum_add_distrib] using congrArg₂ (· + ·) (hu x hx) (hv x hx)
  smul_mem' := by
    intro k u hu x hx
    simpa [character, mul_assoc, Finset.mul_sum] using congrArg ((k : ℝ) * ·) (hu x hx)

-- Casting an integer matrix into the reals preserves the dimension of its column span.
private lemma rank_cast {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    A.rank = (A.map (Int.cast : ℤ → ℝ)).rank := by
  let f := (latticeCast m).toIntLinearMap
  have hi : Function.Injective f := fun a b e ↦ funext fun i ↦ by
    have : ((a i : ℤ) : ℝ) = (b i : ℤ) := congrFun e i
    exact_mod_cast this
  let T := Set.range A.col
  let S := span ℤ (Set.range (Pi.basisFun ℝ (Fin m)))
  have hle : span ℤ (f '' T) ≤ S := by
    apply span_le.mpr
    rintro _ ⟨v, -, rfl⟩
    exact ((Pi.basisFun ℝ (Fin m)).mem_span_iff_repr_mem ℤ _).2 fun i ↦ ⟨v i, rfl⟩
  have hd : DiscreteTopology (span ℤ (f '' T)) := DiscreteTopology.of_continuous_injective
    (f := Submodule.inclusion hle) (continuous_subtype_val.subtype_mk _)
    (Submodule.inclusion_injective hle)
  have hr := Real.finrank_eq_int_finrank_of_discrete hd
  have he : f '' T = Set.range (A.map (Int.cast : ℤ → ℝ)).col := by
    change f '' Set.range A.col = _
    rw [← Set.range_comp]; rfl
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, ← he]
  refine ((span ℤ T).equivMapOfInjective f hi).finrank_eq.trans ?_
  rw [map_span]
  exact hr.symm

private lemma generators {σ : Cone n} (h : IsRational σ) :
    ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
      σ = PointedCone.hull ℝ (Set.range (A.map (Int.cast : ℤ → ℝ)).row) := by
  obtain ⟨s, hs⟩ := h
  let e := (Fintype.equivFin s).symm
  let A : Matrix (Fin (Fintype.card s)) (Fin n) ℤ := fun i ↦ (e i).val
  refine ⟨_, A, hs.trans (congrArg (PointedCone.hull ℝ) ?_)⟩
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
    exact ⟨i, congrArg (fun j : s ↦ latticeCast n j.val) hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, (e i).property, rfl⟩

private lemma perp_rank (σ : Cone n) (hr : IsRational σ) :
    finrank ℤ (perpendicular σ) + coneDimension σ = n := by
  obtain ⟨m, A, he⟩ := generators hr
  let B := A.map (Int.cast : ℤ → ℝ)
  have hspan : coneSpan σ = span ℝ (Set.range B.row) := by
    apply le_antisymm (span_le.mpr ?_) (span_mono ?_)
    · rw [he]; exact PointedCone.hull_le_span _ _
    · rw [he]; exact PointedCone.subset_hull
  have heval (u : Lattice n) (i : Fin m) :
      character n u (B.row i) = ((A.mulVec u i : ℤ) : ℝ) := by
    simp [B, character, Matrix.mulVec, dotProduct, mul_comm]
  have hker : perpendicular σ = LinearMap.ker A.mulVecLin := by
    ext u
    change (∀ x ∈ σ, character n u x = 0) ↔ A.mulVec u = 0
    constructor
    · intro h
      ext i
      have hx : B.row i ∈ σ := he ▸ PointedCone.subset_hull ⟨i, rfl⟩
      exact_mod_cast (heval u i).symm.trans (h _ hx)
    · intro h x hx
      have hle : span ℝ (Set.range B.row) ≤ (character n u).ker := by
        refine span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        change character n u (B.row i) = 0
        rw [heval, h]; simp
      exact hle (hspan ▸ (subset_span hx : x ∈ coneSpan σ))
  have e := (LinearMap.ker A.mulVecLin).finrank_quotient_add_finrank
  rw [A.mulVecLin.quotKerEquivRange.finrank_eq] at e
  rw [hker, coneDimension, hspan, ← B.rank_eq_finrank_span_row, ← rank_cast A, add_comm]
  simpa only [Matrix.rank, finrank_pi, Fintype.card_fin] using e

private lemma face_dim_lt {δ σ : Cone n} (h : δ.IsFaceOf σ) (hne : δ ≠ σ) :
    coneDimension δ < coneDimension σ := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (span_mono h.le) ?_
  intro eqs
  apply hne
  refine le_antisymm h.le fun x hx ↦ ?_
  have hxδ : x ∈ coneSpan δ := eqs ▸ (subset_span hx : x ∈ coneSpan σ)
  obtain ⟨a, ha, b, hb, hab⟩ := PointedCone.mem_span.mp hxδ
  exact h.mem_of_add_mem_left hx (h.le hb) (by rwa [hab, sub_add_cancel])

private lemma no_dual_le_of_proper_face {δ σ : Cone n} (hd : IsRational δ) (hs : IsRational σ)
    (h : δ.IsFaceOf σ) (hne : δ ≠ σ) : ¬dualSemigroup δ ≤ dualSemigroup σ := by
  intro hle
  have hperp : perpendicular δ ≤ perpendicular σ := by
    intro u hu x hx
    have hp : u ∈ dualSemigroup δ := fun y hy ↦ le_of_eq (hu y hy).symm
    have hm : -u ∈ dualSemigroup δ := by
      intro y hy
      simpa [character, Finset.sum_neg_distrib] using le_of_eq (hu y hy)
    have hnonneg := hle hp x hx
    have hnonpos := hle hm x hx
    have neg : character n (-u) x = -character n u x := by
      simp [character, Finset.sum_neg_distrib]
    rw [neg] at hnonpos
    exact le_antisymm (neg_nonneg.mp hnonpos) hnonneg
  have h₁ := Submodule.finrank_mono hperp
  have h₂ := perp_rank δ hd
  have h₃ := perp_rank σ hs
  have h₄ := face_dim_lt h hne
  omega

/-! ## Dimension of a lattice group algebra -/

private def naturalDegrees (d : ℕ) : (Fin d →₀ ℕ) →+ Lattice d where
  toFun a := fun i ↦ (a i : ℤ)
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

private lemma trdeg_laurent (d : ℕ) :
    Algebra.trdeg ℂ (AddMonoidAlgebra ℂ (Lattice d)) = d := by
  let P := MvPolynomial (Fin d) ℂ
  let A := AddMonoidAlgebra ℂ (Lattice d)
  let f : P →ₐ[ℂ] A := AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (naturalDegrees d)
  have hi : Function.Injective (naturalDegrees d) := fun a b h ↦ Finsupp.ext fun i ↦ by
    have : (a i : ℤ) = (b i : ℤ) := congrFun h i
    exact_mod_cast this
  let := f.toRingHom.toAlgebra
  have : IsScalarTower ℂ P A := .of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).2
    (AddMonoidAlgebra.mapDomain_injective hi)
  have mon (a : Fin d →₀ ℕ) (c : ℂ) :
      IsAlgebraic P (AddMonoidAlgebra.single (naturalDegrees d a) c : A) := by
    have h := isAlgebraic_algebraMap (A := A) (AddMonoidAlgebra.single a c : P)
    change IsAlgebraic P (AddMonoidAlgebra.mapDomain (naturalDegrees d) (.single a c)) at h
    simpa using h
  have : Algebra.IsAlgebraic P A := by
    constructor
    intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact isAlgebraic_zero
    | add a b ha hb => exact ha.add hb
    | single u c =>
      let a := Finsupp.equivFunOnFinite.symm (fun i ↦ (u i).toNat)
      let b := Finsupp.equivFunOnFinite.symm (fun i ↦ (-u i).toNat)
      have de : naturalDegrees d b + u = naturalDegrees d a := by
        ext i
        change (((-u i).toNat : ℕ) : ℤ) + u i = ((u i).toNat : ℤ)
        omega
      refine IsAlgebraic.of_mul (y := (AddMonoidAlgebra.single (naturalDegrees d b) 1 : A))
        (mem_nonZeroDivisors_iff_ne_zero.mpr (AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero))
        (mon b 1) ?_
      simpa only [AddMonoidAlgebra.single_mul_single, one_mul, de] using mon a c
  have bt := (IsTranscendenceBasis.mvPolynomial (Fin d) ℂ).algebraMap_comp (A := A)
  simpa using bt.cardinalMk_eq_trdeg.symm

private lemma lattice_algebra_trdeg (n : ℕ) (L : Submodule ℤ (Lattice n)) :
    Algebra.trdeg ℂ (AddMonoidAlgebra ℂ L) = finrank ℤ L := by
  let b := Module.finBasis ℤ L
  let e := b.equivFun.toAddEquiv
  let a := AddMonoidAlgebra.domCongr ℂ ℂ e
  exact (le_antisymm (trdeg_le_of_injective a.toAlgHom a.injective)
    (trdeg_le_of_injective a.symm.toAlgHom a.symm.injective)).trans (trdeg_laurent _)

/-! ## Prime ideals from restrictions of characters -/

private def trivialOn (σ : Cone n) (u : Lattice n) : Prop := ∀ x ∈ σ, character n u x = 0

private lemma trivialOn_zero : trivialOn σ 0 := by simp [trivialOn, character]

/-- Only nonnegativity of the characters on `σ` is used, so the inclusion of duals suffices;
a face `σ ≤ τ` is the special case. -/
private lemma trivialOn_add {u v : dualSemigroup τ} (hle : dualSemigroup τ ≤ dualSemigroup σ) :
    trivialOn σ (u.val + v.val) ↔ trivialOn σ u.val ∧ trivialOn σ v.val := by
  have add (x : RealSpace n) : character n (u.val + v.val) x =
      character n u.val x + character n v.val x := by
    simp [character, add_mul, Finset.sum_add_distrib]
  constructor
  · intro hz
    have eqs (x : RealSpace n) (hx : x ∈ σ) :
        character n u.val x = 0 ∧ character n v.val x = 0 :=
      (add_eq_zero_iff_of_nonneg (hle u.property x hx) (hle v.property x hx)).mp
        ((add x).symm.trans (hz x hx))
    exact ⟨fun x hx ↦ (eqs x hx).1, fun x hx ↦ (eqs x hx).2⟩
  · rintro ⟨hu, hv⟩ x hx
    rw [add, hu x hx, hv x hx, add_zero]

private def faceCharacter (h : σ ≤ τ) : Multiplicative (dualSemigroup τ) →* CoordinateRing ℂ τ := by
  classical
  refine { toFun := fun u ↦ if trivialOn σ u.toAdd.val then AddMonoidAlgebra.single u.toAdd 1 else 0
           map_one' := ?_, map_mul' := ?_ }
  · change (if trivialOn σ 0 then AddMonoidAlgebra.single 0 1 else 0) = _
    rw [ite_eq_left trivialOn_zero]; rfl
  · intro u v
    change (if trivialOn σ (u.toAdd.val + v.toAdd.val) then
      AddMonoidAlgebra.single (u.toAdd + v.toAdd) 1 else 0) = _
    rw [trivialOn_add (u := u.toAdd) (v := v.toAdd) (fun _ hw x hx ↦ hw x (h hx))]
    by_cases hu : trivialOn σ u.toAdd.val <;> by_cases hv : trivialOn σ v.toAdd.val <;>
      simp [hu, hv]

private def faceProjection (h : σ ≤ τ) : CoordinateRing ℂ τ →ₐ[ℂ] CoordinateRing ℂ τ :=
  AddMonoidAlgebra.lift ℂ _ _ (faceCharacter h)

open Classical in
private lemma coeff_projection (h : σ ≤ τ) (f : CoordinateRing ℂ τ) (u : dualSemigroup τ) :
    (faceProjection h f).coeff u = (if trivialOn σ u.val then f.coeff u else 0) := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => by_cases hu : trivialOn σ u.val <;> simp [ha, hb, hu]
  | single v c =>
    by_cases e : v = u
    · subst v
      by_cases hu : trivialOn σ u.val <;>
        simp [faceProjection, AddMonoidAlgebra.lift_single, faceCharacter, hu]
    · by_cases hu : trivialOn σ u.val <;> by_cases hv : trivialOn σ v.val <;>
        simp [faceProjection, AddMonoidAlgebra.lift_single, faceCharacter, hu, hv, e]

private lemma orbitIdeal_eq_ker {F : FiniteFan n} {s t : F.Face} (h : s.val.IsFaceOf t.val) :
    orbitIdeal F s t = RingHom.ker (faceProjection h.le).toRingHom := by
  classical
  let bad : Set (dualSemigroup t.val) := {u | ¬trivialOn s.val u.val}
  have e : orbitIdeal F s t = Ideal.span (AddMonoidAlgebra.of' ℂ _ '' bad) := by
    rw [orbitIdeal, ite_eq_left h]
    congr 1
    ext x
    simp [bad, trivialOn, eq_comm, AddMonoidAlgebra.of']
  ext f
  rw [e, AddMonoidAlgebra.mem_ideal_span_of'_image, RingHom.mem_ker]
  change _ ↔ faceProjection h.le f = 0
  constructor
  · intro hf
    ext u
    rw [coeff_projection]
    by_cases hu : trivialOn s.val u.val
    · rw [ite_eq_left hu]
      by_contra hn
      obtain ⟨v, hv, d, rfl⟩ := hf u (Finsupp.mem_support_iff.mpr hn)
      exact hv ((trivialOn_add (u := d) (v := v) (fun _ hw x hx ↦ hw x (h.le hx))).mp hu).2
    · simp [hu]
  · intro hf u hu
    refine ⟨u, ?_, 0, (zero_add _).symm⟩
    intro hz
    have eqc := congrArg (fun g : CoordinateRing ℂ t.val ↦ g.coeff u) hf
    rw [coeff_projection, ite_eq_left hz] at eqc
    exact (Finsupp.mem_support_iff.mp hu) eqc

private lemma orbitIdeal_prime {F : FiniteFan n} {s t : F.Face} (h : s.val.IsFaceOf t.val) :
    (orbitIdeal F s t).IsPrime := by
  let : UniqueSums (dualSemigroup t.val) := UniqueSums.of_injective_addHom
    (dualSemigroup t.val).subtype.toAddHom Subtype.val_injective inferInstance
  rw [orbitIdeal_eq_ker h]
  exact RingHom.ker_isPrime _

/-! ## The reduced closure of the orbit point -/

private def orbitPoint {F : FiniteFan n} (M : Model F) (s : F.Face) : M.source.scheme.left :=
  (chart F M s).left (⟨orbitIdeal F s s, orbitIdeal_prime (.refl _)⟩ :
    PrimeSpectrum (CoordinateRing ℂ s.val))

private def orbitSheaf {F : FiniteFan n} (M : Model F) (s : F.Face) :
    M.source.scheme.left.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure {orbitPoint M s}, isClosed_closure⟩

private lemma orbitIntegral {F : FiniteFan n} (M : Model F) (s : F.Face) :
    IsIntegral (orbitSheaf M s).subscheme := by
  let : IsReduced (orbitSheaf M s).subscheme :=
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  let : IrreducibleSpace (orbitSheaf M s).subscheme :=
    Subtype.irreducibleSpace (isIrreducible_singleton (x := orbitPoint M s)).closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private def closedSource {F : FiniteFan n} (M : Model F) (s : F.Face) : FieldScheme ℂ where
  scheme := Over.mk ((orbitSheaf M s).subschemeι ≫ M.source.scheme.hom)
  finiteType := inferInstanceAs
    (LocallyOfFiniteType ((orbitSheaf M s).subschemeι ≫ M.source.scheme.hom))
  quasiCompact := inferInstanceAs (QuasiCompact ((orbitSheaf M s).subschemeι ≫ M.source.scheme.hom))
  noetherian :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (orbitSheaf M s).subschemeι
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (orbitSheaf M s).subschemeι }

private def closedInclusion {F : FiniteFan n} (M : Model F) (s : F.Face) :
    (closedSource M s).scheme ⟶ M.source.scheme := Over.homMk (orbitSheaf M s).subschemeι rfl

private lemma inclusion_closed {F : FiniteFan n} (M : Model F) (s : F.Face) :
    IsClosedImmersion (closedInclusion M s).left :=
  inferInstanceAs (IsClosedImmersion (orbitSheaf M s).subschemeι)

private lemma source_proper {F : FiniteFan n} (M : Model F) (s : F.Face) :
    IsProper (closedSource M s).scheme.hom :=
  inferInstanceAs (IsProper ((orbitSheaf M s).subschemeι ≫ M.source.scheme.hom))

private lemma chartOpen {F : FiniteFan n} (M : Model F) (t : F.Face) :
    IsOpenImmersion (chart F M t).left := by
  have : IsIso M.identifies.inv.left := (Over.forget _).map_isIso M.identifies.inv
  exact inferInstanceAs (IsOpenImmersion ((M.realization.chartMap t).left ≫ M.identifies.inv.left))

-- On a reduced scheme, a section vanishes precisely when its distinguished open is empty.
private lemma affineKer {R : CommRingCat} {Y : Scheme} [IsReduced Y] (f : Y ⟶ Spec R) :
    RingHom.ker (((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom) =
      PrimeSpectrum.vanishingIdeal (Set.range f) := by
  ext r
  change f.appTop ((Scheme.ΓSpecIso R).inv r) = 0 ↔ _
  rw [← basicOpen_eq_bot_iff]
  change Y.basicOpen ((f.app ⊤) ((Scheme.ΓSpecIso R).inv r)) = ⊥ ↔ _
  rw [← Scheme.preimage_basicOpen, basicOpen_eq_of_affine]
  rw [PrimeSpectrum.mem_vanishingIdeal]
  constructor
  · intro he y ⟨x, hx⟩
    subst y
    by_contra hn
    have hx : x ∈ f ⁻¹ᵁ PrimeSpectrum.basicOpen r := hn
    rw [he] at hx
    exact hx
  · intro hv
    ext x
    change (¬ r ∈ (f x).asIdeal) ↔ False
    simp [hv (f x) ⟨x, rfl⟩]

private lemma ker_chart {F : FiniteFan n} (M : Model F) (s t : F.Face) :
    RingHom.ker (((Scheme.ΓSpecIso (CommRingCat.of (CoordinateRing ℂ t.val))).inv ≫
      (pullback.snd (closedInclusion M s).left (chart F M t).left).appTop).hom) =
      PrimeSpectrum.vanishingIdeal ((chart F M t).left ⁻¹' {orbitPoint M s}) := by
  let i := (closedInclusion M s).left
  let j := (chart F M t).left
  have : IsOpenImmersion j := chartOpen M t
  have : IsReduced (closedSource M s).scheme.left :=
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  have : IsReduced (pullback i j) := isReduced_of_isOpenImmersion (pullback.fst i j)
  have hi : Set.range i = closure {orbitPoint M s} :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  refine (affineKer (R := CommRingCat.of (CoordinateRing ℂ t.val)) (pullback.snd i j)).trans ?_
  change PrimeSpectrum.vanishingIdeal (Set.range (pullback.snd i j)) =
    PrimeSpectrum.vanishingIdeal (j ⁻¹' {orbitPoint M s})
  refine (congrArg (PrimeSpectrum.vanishingIdeal (R := CoordinateRing ℂ t.val))
    ((Scheme.Pullback.range_snd i j).trans
      ((congrArg (Set.preimage j) hi).trans
        (j.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage j.continuous _)))).trans
    ?_
  exact PrimeSpectrum.vanishingIdeal_closure _

/-! ## Which affine charts meet the orbit closure -/

private lemma faceRingMap_inj (h : σ.IsFaceOf τ) : Function.Injective (faceRingMap ℂ h) :=
  AddMonoidAlgebra.mapDomain_injective (f := dualInclusion h)
    (fun _ _ e ↦ Subtype.ext (congrArg (fun x : dualSemigroup σ ↦ x.val) e))

private lemma faceProjection_map (h : σ.IsFaceOf τ) (f : CoordinateRing ℂ τ) :
    faceProjection (le_refl σ) (faceRingMap ℂ h f) = faceRingMap ℂ h (faceProjection h.le f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single v c =>
    have cv : (dualInclusion h v).val = v.val := rfl
    by_cases hv : trivialOn σ v.val <;>
      simp [faceProjection, AddMonoidAlgebra.lift_single, faceCharacter, cv, hv]

private lemma face_prime_comap {F : FiniteFan n} {s t : F.Face} (h : s.val.IsFaceOf t.val) :
    (orbitIdeal F s s).comap (faceRingMap ℂ h).toRingHom = orbitIdeal F s t := by
  rw [orbitIdeal_eq_ker (PointedCone.IsFaceOf.refl s.val), orbitIdeal_eq_ker h]
  ext f
  change faceProjection (le_refl s.val) (faceRingMap ℂ h f) = 0 ↔ faceProjection h.le f = 0
  rw [faceProjection_map, map_eq_zero_iff _ (faceRingMap_inj h)]

private lemma faceChartIdeal {F : FiniteFan n} (M : Model F) {s t : F.Face}
    (h : s.val.IsFaceOf t.val) :
    RingHom.ker (((Scheme.ΓSpecIso (CommRingCat.of (CoordinateRing ℂ t.val))).inv ≫
      (pullback.snd (closedInclusion M s).left (chart F M t).left).appTop).hom) =
      orbitIdeal F s t := by
  let p : PrimeSpectrum (CoordinateRing ℂ s.val) := ⟨orbitIdeal F s s, orbitIdeal_prime (.refl _)⟩
  let q := (faceMap ℂ h).left p
  have face_eq : (faceMap ℂ h).left ≫ (chart F M t).left = (chart F M s).left := by
    exact congrArg Over.Hom.left (show faceMap ℂ h ≫ chart F M t = chart F M s by
      rw [chart, ← Category.assoc, M.realization.face_naturality]; rfl)
  have eqp : (chart F M t).left q = orbitPoint M s := by
    exact congrArg (fun a : (affineChart ℂ s.val).left ⟶ M.source.scheme.left ↦ a p) face_eq
  have : IsOpenImmersion (chart F M t).left := chartOpen M t
  have pre : (chart F M t).left ⁻¹' {orbitPoint M s} = {q} := by
    ext y
    change (chart F M t).left y = orbitPoint M s ↔ y = q
    rw [← eqp]
    exact (chart F M t).left.isOpenEmbedding.injective.eq_iff
  refine (ker_chart M s t).trans ?_
  exact (congrArg (PrimeSpectrum.vanishingIdeal (R := CoordinateRing ℂ t.val)) pre).trans
    ((PrimeSpectrum.vanishingIdeal_singleton q).trans (face_prime_comap h))

-- An affine open immersion is an isomorphism on local rings, so a regular function on the
-- smaller chart can be written as a fraction with denominator avoiding a specified point.
private lemma chart_fraction {R S : CommRingCat} [IsDomain S] (f : R ⟶ S)
    [IsOpenImmersion (Spec.map f)] (q : PrimeSpectrum S) (z : S) :
    ∃ a b : R, f b ∉ q.asIdeal ∧ z * f b = f a := by
  let p := PrimeSpectrum.comap f.hom q
  let g := Localization.localRingHom p.asIdeal q.asIdeal f.hom rfl
  let es := StructureSheaf.stalkIso S q
  let er := StructureSheaf.stalkIso R p
  have : IsIso ((Spec.map f).stalkMap q) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion (Spec.map f)›).2 q
  obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso ((Spec.map f).stalkMap q)).2
    (es (algebraMap S (Localization.AtPrime q.asIdeal) z))
  have e : es (g (er.symm y)) = es (algebraMap S (Localization.AtPrime q.asIdeal) z) :=
    (ConcreteCategory.congr_hom (localRingHom_comp_stalkIso f q) y).trans hy
  have h := es.injective e
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj p.asIdeal.primeCompl (er.symm y)
  refine ⟨a, b, b.property, ?_⟩
  have ed := congrArg g hab
  have hg (x : R) : g (algebraMap R _ x) = algebraMap S _ (f x) :=
    Localization.localRingHom_to_map p.asIdeal q.asIdeal f.hom rfl x
  rw [map_mul, hg, hg, h, ← map_mul] at ed
  exact (FaithfulSMul.algebraMap_injective S (Localization.AtPrime q.asIdeal)) ed

private lemma dual_le_if_point_lifts {F : FiniteFan n} {s d : F.Face} (h : d.val.IsFaceOf s.val)
    [IsOpenImmersion (faceMap ℂ h).left]
    (q : PrimeSpectrum (CoordinateRing ℂ d.val))
    (hq : (faceMap ℂ h).left q = (⟨orbitIdeal F s s, orbitIdeal_prime (.refl _)⟩ :
      PrimeSpectrum (CoordinateRing ℂ s.val))) : dualSemigroup d.val ≤ dualSemigroup s.val := by
  let f := faceRingMap ℂ h
  let φ : CommRingCat.of (CoordinateRing ℂ s.val) ⟶ CommRingCat.of (CoordinateRing ℂ d.val) :=
    CommRingCat.ofHom f.toRingHom
  have : IsOpenImmersion (Spec.map φ) := ‹IsOpenImmersion (faceMap ℂ h).left›
  let : UniqueSums (dualSemigroup d.val) := UniqueSums.of_injective_addHom
    (dualSemigroup d.val).subtype.toAddHom Subtype.val_injective inferInstance
  have dom : IsDomain (CommRingCat.of (CoordinateRing ℂ d.val)) :=
    inferInstanceAs (IsDomain (AddMonoidAlgebra ℂ (dualSemigroup d.val)))
  have hcomp : q.asIdeal.comap f.toRingHom = orbitIdeal F s s := congrArg PrimeSpectrum.asIdeal hq
  intro u hu
  let w : dualSemigroup d.val := ⟨u, hu⟩
  obtain ⟨a, b, hb, hab⟩ := chart_fraction φ q (AddMonoidAlgebra.single w 1)
  change AddMonoidAlgebra.single w 1 * f b = f a at hab
  have hb' : b ∉ orbitIdeal F s s := by rw [← hcomp]; exact hb
  rw [orbitIdeal_eq_ker (PointedCone.IsFaceOf.refl s.val)] at hb'
  change faceProjection (le_refl s.val) b ≠ 0 at hb'
  obtain ⟨v, hv, hvb⟩ : ∃ v : dualSemigroup s.val, trivialOn s.val v.val ∧ b.coeff v ≠ 0 := by
    by_contra! he
    apply hb'
    ext v
    by_cases hz : trivialOn s.val v.val <;> simp [coeff_projection, hz, he]
  have inj : Function.Injective (dualInclusion h) :=
    fun _ _ e ↦ Subtype.ext (congrArg (fun x : dualSemigroup d.val ↦ x.val) e)
  have c : (f a).coeff (w + dualInclusion h v) ≠ 0 := by
    rw [← hab, AddMonoidAlgebra.coeff_single_mul_add, one_mul]
    change b.coeff.mapDomain (dualInclusion h) (dualInclusion h v) ≠ 0
    rwa [Finsupp.mapDomain_apply_of_injective inj]
  obtain ⟨l, hl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (f := dualInclusion h) (x := a.coeff) c
  have he : l.val = w.val + v.val := congrArg (fun x : dualSemigroup d.val ↦ x.val) hl
  intro x hx
  have pos := l.property x hx
  rw [he] at pos
  have eqc : character n (w.val + v.val) x = character n w.val x + character n v.val x := by
    simp [character, add_mul, Finset.sum_add_distrib]
  simpa only [eqc, hv x hx, add_zero] using pos

-- In a chart not containing the face, the point cannot lift to the overlap chart.
private lemma not_in_chart {F : FiniteFan n} (M : Model F) {s t : F.Face}
    (hn : ¬s.val.IsFaceOf t.val) : orbitPoint M s ∉ Set.range (chart F M t).left := by
  rintro ⟨y, hy⟩
  let d := F.intersection s t
  have hd : d.val.IsFaceOf s.val := F.intersection_face _ s.property _ t.property
  have ht : d.val.IsFaceOf t.val := by
    change (s.val ⊓ t.val).IsFaceOf t.val
    simpa only [inf_comm] using F.intersection_face _ t.property _ s.property
  have hne : d.val ≠ s.val := fun e ↦ hn (e ▸ ht)
  let p : PrimeSpectrum (CoordinateRing ℂ s.val) := ⟨_, orbitIdeal_prime (.refl _)⟩
  let r := M.realization
  have : IsIso M.identifies.inv.left := (Over.forget _).map_isIso M.identifies.inv
  have eqp : (r.chartMap s).left p = (r.chartMap t).left y :=
    M.identifies.inv.left.isOpenEmbedding.injective hy.symm
  have hpb : IsPullback (faceMap ℂ hd).left (faceMap ℂ ht).left
      (r.chartMap s).left (r.chartMap t).left := (Over.forget _).map_isPullback (r.overlaps s t)
  obtain ⟨q, hq, -⟩ := Scheme.exists_preimage_of_isPullback hpb p y eqp
  have nat : (faceMap ℂ hd).left ≫ (r.chartMap s).left = (r.chartMap d).left :=
    congrArg Over.Hom.left (r.face_naturality s d hd)
  have : IsOpenImmersion ((faceMap ℂ hd).left ≫ (r.chartMap s).left) := nat ▸ r.openCharts d
  have : IsOpenImmersion (faceMap ℂ hd).left := IsOpenImmersion.of_comp _ (r.chartMap s).left
  exact no_dual_le_of_proper_face (F.rational _ d.property) (F.rational _ s.property) hd hne
    (dual_le_if_point_lifts (s := s) (d := d) hd q hq)

private lemma allChartIdeals {F : FiniteFan n} (M : Model F) (s t : F.Face) :
    RingHom.ker (((Scheme.ΓSpecIso (CommRingCat.of (CoordinateRing ℂ t.val))).inv ≫
      (pullback.snd (closedInclusion M s).left (chart F M t).left).appTop).hom) =
      orbitIdeal F s t := by
  by_cases h : s.val.IsFaceOf t.val
  · exact faceChartIdeal M h
  · refine (ker_chart M s t).trans ?_
    have e := Set.preimage_singleton_eq_empty.mpr (not_in_chart M h)
    exact (congrArg (PrimeSpectrum.vanishingIdeal (R := CoordinateRing ℂ t.val)) e).trans
      (PrimeSpectrum.vanishingIdeal_empty.trans (by simp [orbitIdeal, h]))

/-! ## Dimension on the affine charts -/

-- Embed the face quotient in the group algebra of characters perpendicular to the orbit cone.
open Classical in
private def perpMonomial (h : σ ≤ τ) : Multiplicative (dualSemigroup τ) →*
    AddMonoidAlgebra ℂ (perpendicular σ) where
  toFun u := if hz : trivialOn σ u.toAdd.val then
    AddMonoidAlgebra.single ⟨u.toAdd.val, hz⟩ 1 else 0
  map_one' := by dsimp; simp only [dite_eq_left trivialOn_zero]; rfl
  map_mul' u v := by
    have iff := trivialOn_add (u := u.toAdd) (v := v.toAdd) (fun _ hw x hx ↦ hw x (h hx))
    change (if hz : trivialOn σ (u.toAdd.val + v.toAdd.val) then
      AddMonoidAlgebra.single (⟨u.toAdd.val + v.toAdd.val, hz⟩ : perpendicular σ) (1 : ℂ)
      else 0) = _
    by_cases hu : trivialOn σ u.toAdd.val <;> by_cases hv : trivialOn σ v.toAdd.val <;>
      simp [iff, hu, hv]
    rfl

private def perpMap (h : σ ≤ τ) : CoordinateRing ℂ τ →ₐ[ℂ] AddMonoidAlgebra ℂ (perpendicular σ) :=
  AddMonoidAlgebra.lift ℂ _ _ (perpMonomial h)

open Classical in
private lemma perpMap_single (h : σ ≤ τ) (u : dualSemigroup τ) (c : ℂ) :
    perpMap h (AddMonoidAlgebra.single u c) =
      if hz : trivialOn σ u.val then AddMonoidAlgebra.single ⟨u.val, hz⟩ c else 0 := by
  by_cases hu : trivialOn σ u.val <;> simp [perpMap, AddMonoidAlgebra.lift_single, perpMonomial, hu]

private lemma perpMap_ker {F : FiniteFan n} {s t : F.Face} (h : s.val.IsFaceOf t.val) :
    orbitIdeal F s t = RingHom.ker (perpMap h.le).toRingHom := by
  rw [orbitIdeal_eq_ker h]
  let a := AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (dualSemigroup t.val).subtype
  let b := AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (perpendicular s.val).subtype.toAddMonoidHom
  have ha : Function.Injective a := AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
  have hb : Function.Injective b := AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
  have e (f : CoordinateRing ℂ t.val) : a (faceProjection h.le f) = b (perpMap h.le f) := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp [hf, hg]
    | single u c =>
      by_cases hu : trivialOn s.val u.val <;>
        simp [perpMap_single, a, b, faceProjection, faceCharacter, AddMonoidAlgebra.lift_single, hu]
  ext f
  change faceProjection h.le f = 0 ↔ perpMap h.le f = 0
  rw [← map_eq_zero_iff a ha, e, map_eq_zero_iff b hb]

private lemma perpMap_surj (σ : Cone n) : Function.Surjective (perpMap (le_refl σ)) := by
  intro a
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy => obtain ⟨f, rfl⟩ := hx; obtain ⟨g, rfl⟩ := hy; exact ⟨f + g, map_add _ _ _⟩
  | single u c =>
    let v : dualSemigroup σ := ⟨u.val, fun x hx ↦ (u.property x hx).symm.le⟩
    exact ⟨AddMonoidAlgebra.single v c, (perpMap_single _ _ _).trans (dite_eq_left u.property)⟩

private lemma coordinate_finite {F : FiniteFan n} (M : Model F) (t : F.Face) :
    Algebra.FiniteType ℂ (CoordinateRing ℂ t.val) := by
  have : IsOpenImmersion (chart F M t).left := chartOpen M t
  have h : LocallyOfFiniteType (Spec.algebraMap ℂ (CoordinateRing ℂ t.val)) := by
    change LocallyOfFiniteType (affineChart ℂ t.val).hom
    rw [← (chart F M t).w]
    infer_instance
  apply RingHom.finiteType_algebraMap.mp
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
    (φ := CommRingCat.ofHom (algebraMap ℂ (CoordinateRing ℂ t.val)))).mp h

private lemma krullDim_closed_affine {R : CommRingCat} {Y : Scheme} (f : Y ⟶ Spec R)
    [IsClosedImmersion f] : topologicalKrullDim Y = ringKrullDim
      (R ⧸ RingHom.ker (((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom)) := by
  have : IsAffine Y := isAffine_of_isAffineHom f
  let e := Y.isoSpec.hom.homeomorph
  let ψ := ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom
  have sur : Function.Surjective ψ := (f.app_surjective ⊤ (isAffineOpen_top _)).comp
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).2
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := Γ(Y, ⊤))).trans
      (ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective sur)).symm)

private abbrev piece {F : FiniteFan n} (M : Model F) (s t : F.Face) : Scheme :=
  pullback (closedInclusion M s).left (chart F M t).left

private lemma dim_piece {F : FiniteFan n} (M : Model F) (s t : F.Face) :
    topologicalKrullDim (piece M s t) =
      ringKrullDim (CoordinateRing ℂ t.val ⧸ orbitIdeal F s t) := by
  let f := pullback.snd (closedInclusion M s).left (chart F M t).left
  have hf : IsClosedImmersion f :=
    @MorphismProperty.IsStableUnderBaseChange.of_isPullback Scheme _ _
      IsClosedImmersion.isStableUnderBaseChange _ _ _ _ _ _ _ _
      (IsPullback.of_hasPullback (closedInclusion M s).left (chart F M t).left)
      (inclusion_closed M s)
  exact (@krullDim_closed_affine (CommRingCat.of (CoordinateRing ℂ t.val)) _ f hf).trans
    (congrArg (fun J : Ideal (CoordinateRing ℂ t.val) ↦ ringKrullDim (_ ⧸ J))
      (allChartIdeals M s t))

private lemma dim_piece_le {F : FiniteFan n} (M : Model F) (s t : F.Face) :
    topologicalKrullDim (piece M s t) ≤ ((n - coneDimension s.val : ℕ) : WithBot ℕ∞) := by
  rw [dim_piece]
  by_cases h : s.val.IsFaceOf t.val
  · have := coordinate_finite M t
    let J := orbitIdeal F s t
    have : J.IsPrime := orbitIdeal_prime h
    let A := CoordinateRing ℂ t.val ⧸ J
    have hx : Algebra.trdeg ℂ A ≤ Algebra.trdeg ℂ (AddMonoidAlgebra ℂ (perpendicular s.val)) := by
      change Algebra.trdeg ℂ (CoordinateRing ℂ t.val ⧸ orbitIdeal F s t) ≤ _
      rw [perpMap_ker h]
      exact trdeg_le_of_injective (Ideal.kerLiftAlg _) (Ideal.kerLiftAlg_injective _)
    rw [lattice_algebra_trdeg] at hx
    have e := perp_rank s.val (F.rational _ s.property)
    have he : Module.finrank ℤ (perpendicular s.val) = n - coneDimension s.val := by omega
    rw [he] at hx
    change ringKrullDim A ≤ _
    rw [Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType ℂ A]
    exact WithBot.coe_le_coe.mpr (Cardinal.toENat_le_natCast.mpr hx)
  · rw [orbitIdeal, ite_eq_right h]
    exact ringKrullDim_eq_bot_of_subsingleton.trans_le bot_le

private lemma dim_piece_self {F : FiniteFan n} (M : Model F) (s : F.Face) :
    topologicalKrullDim (piece M s s) = ((n - coneDimension s.val : ℕ) : WithBot ℕ∞) := by
  rw [dim_piece, perpMap_ker (PointedCone.IsFaceOf.refl s.val)]
  let e := Ideal.quotientKerAlgEquivOfSurjective (perpMap_surj s.val)
  refine (ringKrullDim_eq_of_ringEquiv e.toRingEquiv).trans ?_
  have := coordinate_finite M s
  have : Algebra.FiniteType ℂ (AddMonoidAlgebra ℂ (perpendicular s.val)) :=
    Algebra.FiniteType.of_surjective _ (perpMap_surj s.val)
  have : UniqueSums (perpendicular s.val) := UniqueSums.of_injective_addHom
    (perpendicular s.val).subtype.toAddMonoidHom.toAddHom Subtype.val_injective inferInstance
  rw [Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType ℂ _, lattice_algebra_trdeg]
  have e' := perp_rank s.val (F.rational _ s.property)
  have he : Module.finrank ℤ (perpendicular s.val) = n - coneDimension s.val := by omega
  rw [he, Cardinal.toENat_nat, WithBot.coe_natCast]
/-! ## Global dimension and the orbit closures -/

private lemma charts_cover {F : FiniteFan n} (M : Model F) (x : M.source.scheme.left) :
    ∃ t : F.Face, x ∈ Set.range (chart F M t).left := by
  obtain ⟨t, y, e⟩ := M.realization.cover (M.identifies.hom.left x)
  refine ⟨t, y, ?_⟩
  change M.identifies.inv.left ((M.realization.chartMap t).left y) = x
  rw [e]
  exact congrArg (fun f : M.source.scheme.left ⟶ M.source.scheme.left ↦ f x)
    (congrArg Over.Hom.left M.identifies.hom_inv_id)

private lemma dim_source {F : FiniteFan n} (M : Model F) (s : F.Face) :
    topologicalKrullDim (closedSource M s).scheme.left =
      ((n - coneDimension s.val : ℕ) : WithBot ℕ∞) := by
  let i := (closedInclusion M s).left
  have hi (t : F.Face) : IsOpenImmersion (pullback.fst i (chart F M t).left) := by
    have := chartOpen M t
    infer_instance
  apply le_antisymm
  · rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints
      (α := (closedSource M s).scheme.left)), Order.krullDim_eq_iSup_coheight]
    refine iSup_le fun x ↦ ?_
    obtain ⟨t, ht⟩ := charts_cover M (i x)
    have hx : x ∈ Set.range (pullback.fst i (chart F M t).left) := by
      rw [Scheme.Pullback.range_fst]; exact ht
    obtain ⟨y, rfl⟩ := hx
    let g := pullback.fst i (chart F M t).left
    rw [g.isOpenEmbedding.coheight_eq (x := y)]
    exact (Order.coheight_le_krullDim y).trans
      ((Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := piece M s t))).symm.le.trans
        (dim_piece_le M s t))
  · rw [← dim_piece_self M s]
    exact (pullback.fst i (chart F M s).left).isOpenEmbedding.isInducing.topologicalKrullDim_le

/-- **The torus-orbit closures of a toric variety.** For a finite fan $F$ in $\mathbb{R}^n$ and a
proper complex scheme $X$ identified with a realization of $F$ by affine charts $U_\tau$
(`Model F`): for every cone $\sigma$ of $F$, an integral proper complex scheme $V(\sigma)$ of
dimension $n - \dim \sigma$ with a closed immersion into $X$, such that for every cone $\tau$ the
ideal of $V(\sigma) \cap U_\tau$ in $\mathbb{C}[\tau^\vee \cap \mathbb{Z}^n]$ is generated by the
characters of $\tau^\vee \cap \mathbb{Z}^n$ not vanishing on $\sigma$ when $\sigma$ is a face of
$\tau$, and is the unit ideal otherwise. -/
public noncomputable def orbitClosures (n : ℕ) (F : FiniteFan n) (M : Model F) :
    OrbitClosures F M where
  source := closedSource M
  inclusion := closedInclusion M
  closed := inclusion_closed M
  integral := orbitIntegral M
  proper := source_proper M
  dimension := dim_source M
  chartIdeal := allChartIdeals M

end WantedExt.AlgebraicGeometry.ToricOperationalChowWanted
