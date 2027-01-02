/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.Semisimple.Defs

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.AdjointAction.Derivation
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Lie.SemiDirect
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Sort
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Nilpotent
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

import MathlibExt.Algebra.Lie.LeviDecomposition
import MathlibExt.Algebra.Lie.UniversalEnveloping.Induction
import MathlibExt.Algebra.Lie.UniversalEnveloping.PBW.Basis
import MathlibExt.Algebra.Lie.UniversalEnveloping.PBW.FilteredCoordinates

attribute [local instance 100] LieRing.ofAssociativeRing

@[expose] public section

/-!
# Ado's theorem

This file proves Ado's theorem over every field. In characteristic zero it builds
finite-dimensional representations from quotients of universal enveloping algebras, then uses the
Levi decomposition. In positive characteristic it uses Iwasawa's quotient of the universal
enveloping algebra by central Frobenius relations.
-/

namespace MathlibExt.Algebra.Lie.LandmarkWanted

/-- Let `ρ` be a representation of a Lie algebra `L` over a field `K` on a finite-dimensional
vector space `V`. Some representation `ρ'` of `L` on a space `K^n` has kernel contained in that
of `ρ`, and `ρ' x` is nilpotent whenever `ρ x` is. -/
private theorem ado_transport_fin
    {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (ρ : L →ₗ⁅K⁆ Module.End K V) :
    ∃ (n : ℕ) (ρ' : L →ₗ⁅K⁆ Module.End K (Fin n → K)),
      (∀ x, ρ' x = 0 → ρ x = 0) ∧ ∀ x, IsNilpotent (ρ x) → IsNilpotent (ρ' x) := by
  let e := (Module.finBasis K V).equivFun
  exact ⟨Module.finrank K V, e.lieConj.toLieHom.comp ρ,
    fun x hx => e.lieConj.injective (hx.trans (map_zero e.lieConj).symm),
    fun x hx => hx.map (e.conjAlgEquiv K)⟩

private def adoDirectSum
    {K L V W : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : L →ₗ⁅K⁆ Module.End K V) (σ : L →ₗ⁅K⁆ Module.End K W) :
    L →ₗ⁅K⁆ Module.End K (V × W) :=
  (LinearMap.prodMapAlgHom K V W).toLieHom.comp (ρ.prod σ)

private theorem adoDirectSum_eq_zero_iff
    {K L V W : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : L →ₗ⁅K⁆ Module.End K V) (σ : L →ₗ⁅K⁆ Module.End K W) (x : L) :
    adoDirectSum ρ σ x = 0 ↔ ρ x = 0 ∧ σ x = 0 := by
  constructor
  · intro h
    constructor
    · ext v
      exact congrArg Prod.fst (LinearMap.congr_fun h (v, 0))
    · ext w
      exact congrArg Prod.snd (LinearMap.congr_fun h (0, w))
  · rintro ⟨hρ, hσ⟩
    change (ρ x).prodMap (σ x) = 0
    rw [hρ, hσ]
    exact LinearMap.prodMap_zero

private def adoAbelianShearLinear
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] :
    L →ₗ[K] Module.End K (L × K) where
  toFun x :=
    { toFun := fun p => (p.2 • x, 0)
      map_add' := by
        intro p q
        ext <;> simp [add_smul]
      map_smul' := by
        intro c p
        ext <;> simp [mul_smul] }
  map_add' x y := by
    ext p <;> simp [smul_add]
  map_smul' c x := by
    ext p <;> simp [smul_smul, mul_comm]

private def adoAbelianShear
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [IsLieAbelian L] :
    L →ₗ⁅K⁆ Module.End K (L × K) where
  toLinearMap := adoAbelianShearLinear
  map_lie' := by
    intro x y
    rw [trivial_lie_zero L L]
    ext p <;> simp [adoAbelianShearLinear, Module.End.lie_apply]

private theorem adoAbelianShear_injective
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [IsLieAbelian L] :
    Function.Injective (adoAbelianShear (K := K) (L := L)) := by
  intro x y h
  have hxy := LinearMap.congr_fun h (0, 1)
  simpa [adoAbelianShear, adoAbelianShearLinear] using congrArg Prod.fst hxy

/-- For an abelian Lie algebra `L` over a commutative ring, every operator of the shear
representation on `L × K` is nilpotent: its square is zero. -/
private theorem adoAbelianShear_isNilpotent
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [IsLieAbelian L] (x : L) :
    IsNilpotent (adoAbelianShear (K := K) x) :=
  ⟨2, by ext p <;> simp [pow_two, adoAbelianShear, adoAbelianShearLinear]⟩

/-- Let `ρ` be a representation over a commutative ring of a Lie algebra `L` that kills no nonzero
central element. Then the direct sum of `ρ` and the adjoint representation kills no nonzero
element of `L`. -/
private theorem ado_faithful_of_faithful_on_center
    {K L V : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V]
    (ρ : L →ₗ⁅K⁆ Module.End K V)
    (hρ : ∀ x : L, x ∈ LieAlgebra.center K L → ρ x = 0 → x = 0)
    (x : L) (hx : adoDirectSum ρ (LieModule.toEnd K L L) x = 0) : x = 0 := by
  obtain ⟨hρzero, hadzero⟩ := (adoDirectSum_eq_zero_iff ρ (LieModule.toEnd K L L) x).mp hx
  refine hρ x ?_ hρzero
  rw [← LieAlgebra.self_module_ker_eq_center K L, LieModule.mem_ker]
  exact LinearMap.congr_fun hadzero

private def adoLieDerivationToSquareZero
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L L) :
    L →ₗ⁅K⁆ TrivSqZeroExt (UniversalEnvelopingAlgebra K L)
      (UniversalEnvelopingAlgebra K L) where
  toLinearMap := (UniversalEnvelopingAlgebra.ι K).toLinearMap.prod
    ((UniversalEnvelopingAlgebra.ι K).toLinearMap.comp D.toLinearMap)
  map_lie' := by
    intro x y
    apply TrivSqZeroExt.ext
    · exact LieHom.map_lie (UniversalEnvelopingAlgebra.ι K) x y
    · change UniversalEnvelopingAlgebra.ι K (D ⁅x, y⁆) =
        (UniversalEnvelopingAlgebra.ι K x * UniversalEnvelopingAlgebra.ι K (D y) +
          UniversalEnvelopingAlgebra.ι K (D x) * UniversalEnvelopingAlgebra.ι K y) -
        (UniversalEnvelopingAlgebra.ι K y * UniversalEnvelopingAlgebra.ι K (D x) +
          UniversalEnvelopingAlgebra.ι K (D y) * UniversalEnvelopingAlgebra.ι K x)
      rw [D.apply_lie_eq_add, map_add, LieHom.map_lie, LieHom.map_lie]
      simp only [Ring.lie_def]
      noncomm_ring

private def adoUniversalLift
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L L) :
    UniversalEnvelopingAlgebra K L →ₐ[K]
      TrivSqZeroExt (UniversalEnvelopingAlgebra K L)
        (UniversalEnvelopingAlgebra K L) :=
  UniversalEnvelopingAlgebra.lift K (adoLieDerivationToSquareZero D)

private theorem adoUniversalLift_fst
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L L) (u : UniversalEnvelopingAlgebra K L) :
    (adoUniversalLift D u).fst = u := by
  let f := (TrivSqZeroExt.fstHom K (UniversalEnvelopingAlgebra K L)
    (UniversalEnvelopingAlgebra K L)).comp (adoUniversalLift D)
  have hf : f = AlgHom.id K (UniversalEnvelopingAlgebra K L) := by
    apply UniversalEnvelopingAlgebra.hom_ext K
    ext x
    change (adoUniversalLift D (UniversalEnvelopingAlgebra.ι K x)).fst =
      UniversalEnvelopingAlgebra.ι K x
    rw [adoUniversalLift, UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  exact DFunLike.congr_fun hf u

private def adoExtendDerivation
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L L) :
    UniversalEnvelopingAlgebra K L →ₗ[K] UniversalEnvelopingAlgebra K L :=
  (LinearMap.snd K (UniversalEnvelopingAlgebra K L)
    (UniversalEnvelopingAlgebra K L)).comp (adoUniversalLift D).toLinearMap

private theorem adoExtendDerivation_ι
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L L) (x : L) :
    adoExtendDerivation D (UniversalEnvelopingAlgebra.ι K x) =
      UniversalEnvelopingAlgebra.ι K (D x) := by
  change (adoUniversalLift D (UniversalEnvelopingAlgebra.ι K x)).snd = _
  rw [adoUniversalLift, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

private theorem adoExtendDerivation_mul
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L L) (u v : UniversalEnvelopingAlgebra K L) :
    adoExtendDerivation D (u * v) =
      u * adoExtendDerivation D v + adoExtendDerivation D u * v := by
  change (adoUniversalLift D (u * v)).snd = _
  rw [map_mul, TrivSqZeroExt.snd_mul, adoUniversalLift_fst,
    adoUniversalLift_fst]
  rfl

/-- Let `d` be a linear endomorphism of an algebra over a commutative ring with
`d (u * v) = u * d v + d u * v` for all `u` and `v`. Then `d` vanishes on scalars. -/
private theorem adoDerivation_algebraMap
    {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (d : A →ₗ[K] A) (hd : ∀ u v, d (u * v) = u * d v + d u * v) (c : K) :
    d (algebraMap K A c) = 0 := by
  have h : d 1 = 0 := by simpa using hd 1 1
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_zero]

private theorem ado_derivation_ext
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (d e : UniversalEnvelopingAlgebra K L →ₗ[K] UniversalEnvelopingAlgebra K L)
    (hd : ∀ u v, d (u * v) = u * d v + d u * v)
    (he : ∀ u v, e (u * v) = u * e v + e u * v)
    (hι : ∀ x, d (UniversalEnvelopingAlgebra.ι K x) =
      e (UniversalEnvelopingAlgebra.ι K x)) : d = e := by
  ext u
  induction u using UniversalEnvelopingAlgebra.induction K L with
  | algebraMap r => rw [adoDerivation_algebraMap d hd, adoDerivation_algebraMap e he]
  | ι x => exact hι x
  | mul x y hx hy => rw [hd, he, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem adoExtendDerivation_add
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (D E : LieDerivation K L L) :
    adoExtendDerivation (D + E) = adoExtendDerivation D + adoExtendDerivation E := by
  apply ado_derivation_ext
  · exact adoExtendDerivation_mul (D + E)
  · intro u v
    simp only [LinearMap.add_apply, adoExtendDerivation_mul]
    noncomm_ring
  · intro x
    change adoExtendDerivation (D + E) (UniversalEnvelopingAlgebra.ι K x) =
      adoExtendDerivation D (UniversalEnvelopingAlgebra.ι K x) +
        adoExtendDerivation E (UniversalEnvelopingAlgebra.ι K x)
    rw [adoExtendDerivation_ι, adoExtendDerivation_ι, adoExtendDerivation_ι]
    simp

private theorem adoExtendDerivation_smul
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (c : K) (D : LieDerivation K L L) :
    adoExtendDerivation (c • D) = c • adoExtendDerivation D := by
  apply ado_derivation_ext
  · exact adoExtendDerivation_mul (c • D)
  · intro u v
    simp only [LinearMap.smul_apply, adoExtendDerivation_mul, smul_add,
      mul_smul_comm, smul_mul_assoc]
  · intro x
    change adoExtendDerivation (c • D) (UniversalEnvelopingAlgebra.ι K x) =
      c • adoExtendDerivation D (UniversalEnvelopingAlgebra.ι K x)
    rw [adoExtendDerivation_ι, adoExtendDerivation_ι]
    simp

private theorem adoExtendDerivation_lie
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (D E : LieDerivation K L L) :
    adoExtendDerivation ⁅D, E⁆ = ⁅adoExtendDerivation D, adoExtendDerivation E⁆ := by
  apply ado_derivation_ext
  · exact adoExtendDerivation_mul ⁅D, E⁆
  · intro u v
    change adoExtendDerivation D (adoExtendDerivation E (u * v)) -
        adoExtendDerivation E (adoExtendDerivation D (u * v)) =
      u * (adoExtendDerivation D (adoExtendDerivation E v) -
        adoExtendDerivation E (adoExtendDerivation D v)) +
      (adoExtendDerivation D (adoExtendDerivation E u) -
        adoExtendDerivation E (adoExtendDerivation D u)) * v
    simp only [adoExtendDerivation_mul, map_add]
    noncomm_ring
  · intro x
    change adoExtendDerivation ⁅D, E⁆ (UniversalEnvelopingAlgebra.ι K x) =
      adoExtendDerivation D
          (adoExtendDerivation E (UniversalEnvelopingAlgebra.ι K x)) -
        adoExtendDerivation E
          (adoExtendDerivation D (UniversalEnvelopingAlgebra.ι K x))
    rw [adoExtendDerivation_ι, adoExtendDerivation_ι, adoExtendDerivation_ι,
      adoExtendDerivation_ι, adoExtendDerivation_ι, LieDerivation.lie_apply, map_sub]

private def adoExtendDerivationHom
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] :
    LieDerivation K L L →ₗ⁅K⁆
      Module.End K (UniversalEnvelopingAlgebra K L) where
  toLinearMap :=
    { toFun := adoExtendDerivation
      map_add' := adoExtendDerivation_add
      map_smul' := adoExtendDerivation_smul }
  map_lie' := fun {D E} => adoExtendDerivation_lie D E

private def adoIdealAd
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) : L →ₗ⁅K⁆ LieDerivation K I I where
  toLinearMap :=
    { toFun := fun x =>
        { toLinearMap := LieModule.toEnd K L I x
          leibniz' := by
            intro y z
            apply Subtype.ext
            change ⁅x, ⁅y.1, z.1⁆⁆ = ⁅y.1, ⁅x, z.1⁆⁆ - ⁅z.1, ⁅x, y.1⁆⁆
            rw [sub_eq_add_neg, ← lie_skew z.1 ⁅x, y.1⁆, lie_lie x y.1 z.1]
            abel }
      map_add' := by
        intro x y
        ext z
        simp
      map_smul' := by
        intro c x
        ext z
        simp }
  map_lie' := by
    intro x y
    ext z
    exact lie_lie x y z.1

private def adoLeftRegularLie
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] :
    L →ₗ⁅K⁆ Module.End K (UniversalEnvelopingAlgebra K L) :=
  (Algebra.lmul K (UniversalEnvelopingAlgebra K L)).toLieHom.comp
    (UniversalEnvelopingAlgebra.ι K)

private def adoSemidirectRepresentation
    {K I H : Type*} [CommRing K] [LieRing I] [LieAlgebra K I]
    [LieRing H] [LieAlgebra K H] (ψ : H →ₗ⁅K⁆ LieDerivation K I I) :
    (I ⋊⁅ψ⁆ H) →ₗ⁅K⁆ Module.End K (UniversalEnvelopingAlgebra K I) where
  toLinearMap :=
    (adoLeftRegularLie (K := K) (L := I)).toLinearMap.comp
        (LieAlgebra.SemiDirectSum.projl ψ) +
      ((adoExtendDerivationHom (K := K) (L := I)).comp ψ).toLinearMap.comp
        (LieAlgebra.SemiDirectSum.projr ψ).toLinearMap
  map_lie' := by
    intro x y
    ext u
    change
      UniversalEnvelopingAlgebra.ι K
            (⁅x.left, y.left⁆ + ψ x.right y.left - ψ y.right x.left) * u +
          adoExtendDerivation (ψ ⁅x.right, y.right⁆) u =
        (UniversalEnvelopingAlgebra.ι K x.left *
              (UniversalEnvelopingAlgebra.ι K y.left * u +
                adoExtendDerivation (ψ y.right) u) +
            adoExtendDerivation (ψ x.right)
              (UniversalEnvelopingAlgebra.ι K y.left * u +
                adoExtendDerivation (ψ y.right) u)) -
          (UniversalEnvelopingAlgebra.ι K y.left *
              (UniversalEnvelopingAlgebra.ι K x.left * u +
                adoExtendDerivation (ψ x.right) u) +
            adoExtendDerivation (ψ y.right)
              (UniversalEnvelopingAlgebra.ι K x.left * u +
                adoExtendDerivation (ψ x.right) u))
    rw [LieHom.map_lie ψ]
    have hlie := LinearMap.congr_fun
      (adoExtendDerivation_lie (ψ x.right) (ψ y.right)) u
    change adoExtendDerivation ⁅ψ x.right, ψ y.right⁆ u =
      adoExtendDerivation (ψ x.right) (adoExtendDerivation (ψ y.right) u) -
        adoExtendDerivation (ψ y.right) (adoExtendDerivation (ψ x.right) u) at hlie
    rw [hlie]
    simp only [map_add, map_sub, LieHom.map_lie, adoExtendDerivation_mul,
      adoExtendDerivation_ι, Ring.lie_def]
    noncomm_ring

private abbrev adoUEA
    (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L] :=
  UniversalEnvelopingAlgebra K L

open UniversalEnvelopingAlgebra

/-- Let `L` be a Lie algebra over a commutative ring with a basis indexed by a linear order. If
the word `v` is a permutation of `u` and `u` has at most `q + 1` letters, then the products of
`u` and `v` in the enveloping algebra differ by an element of filtration degree at most `q`. -/
private theorem adoWord_sub_word_mem_of_perm
    {K L I : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [LinearOrder I]
    (b : Module.Basis I K L) {u v : List I} (h : u.Perm v) {q : ℕ} (hq : u.length ≤ q + 1) :
    PBW.basisWord b u - PBW.basisWord b v ∈ degreeFiltration K L q := by
  have hexp : PBW.wordExponent v = PBW.wordExponent u :=
    congrArg Multiset.toFinsupp (Multiset.coe_eq_coe.mpr h.symm)
  have hu := PBW.polynomialCoordinates_word_leading b u q hq
  have hv := PBW.polynomialCoordinates_word_leading b v q (h.length_eq ▸ hq)
  rw [hexp] at hv
  rw [← PBW.polynomialCoordinates_mem_degree_iff b, map_sub]
  simpa using Submodule.sub_mem _ hu hv

/-- If the prescribed numbers `c i` have a sum smaller than the length of a word `w` in the
letters `Fin d`, then some letter `i` occurs at least `c i` times in `w`. -/
private theorem adoExists_le_count {d : ℕ} (c : Fin d → ℕ) (w : List (Fin d))
    (h : ∑ i, c i < w.length) : ∃ i, c i ≤ w.count i := by
  by_contra! hn
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hn i).le)
  have hcount := Multiset.sum_count_eq_card (s := Finset.univ) (m := (w : Multiset (Fin d)))
    (by simp)
  simp only [Multiset.coe_count, Multiset.coe_card] at hcount
  omega

/-- Let `L` be a Lie algebra over a commutative ring `K` with a basis `b` indexed by `Fin d`, and
let `Q` be a two-sided ideal of the enveloping algebra. If each `ι (b i) ^ (B + 1)` lies in `Q`
modulo elements of filtration degree at most `B`, then the quotient by `Q` is a finite
`K`-module. -/
private theorem adoQuotient_finite_of_power_relations
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    {d B : ℕ} (Q : Ideal (adoUEA K L)) [Q.IsTwoSided]
    (b : Module.Basis (Fin d) K L)
    (hpow : ∀ i : Fin d, ι K (b i) ^ (B + 1) ∈
      (Q : Submodule (adoUEA K L) (adoUEA K L)).restrictScalars K ⊔ degreeFiltration K L B) :
    Module.Finite K (adoUEA K L ⧸
      (Q : Submodule (adoUEA K L) (adoUEA K L)).restrictScalars K) := by
  let qK := (Q : Submodule (adoUEA K L) (adoUEA K L)).restrictScalars K
  let N := d * (B + 1)
  have hword (w : List (Fin d)) : PBW.basisWord b w ∈ qK ⊔ degreeFiltration K L N := by
    induction hlen : w.length using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      by_cases hw : w.length ≤ N
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨w.map b, by simpa using hw, rfl⟩)
      obtain ⟨i, hi⟩ := adoExists_le_count (fun _ => B + 1) w (by simpa [N] using hw)
      obtain ⟨rest, hperm⟩ := (List.replicate_sublist_iff.mpr hi).exists_perm_append
      have hrest : B + 1 + rest.length = w.length := by simpa using hperm.length_eq.symm
      have hdiff := adoWord_sub_word_mem_of_perm b hperm (q := B + rest.length) (by omega)
      obtain ⟨q, hq, s, hs, hqs⟩ := Submodule.mem_sup.mp (hpow i)
      have hs' : s * PBW.basisWord b rest ∈ degreeFiltration K L (B + rest.length) :=
        mul_mem_degreeFiltration K L hs (Submodule.subset_span ⟨rest.map b, by simp, rfl⟩)
      have heq : PBW.basisWord b w = q * PBW.basisWord b rest +
          (s * PBW.basisWord b rest +
            (PBW.basisWord b w - PBW.basisWord b (List.replicate (B + 1) i ++ rest))) := by
        rw [PBW.basisWord_append, show PBW.basisWord b (List.replicate (B + 1) i) = q + s by
          simp [hqs, PBW.basisWord, word], add_mul]
        abel
      have hle : degreeFiltration K L (B + rest.length) ≤ qK ⊔ degreeFiltration K L N := by
        rw [PBW.degreeFiltration_eq_orderedDegreeSpan b (B + rest.length)]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨v, hv, rfl⟩
        change v.val.length ≤ _ at hv
        exact ih v.val.length (by omega) v.val rfl
      rw [heq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Q.mul_mem_right _ hq))
        (hle (Submodule.add_mem _ hs' hdiff))
  have htop : qK ⊔ degreeFiltration K L N = ⊤ := by
    rw [← top_le_iff, ← PBW.orderedWord_spanning b]
    exact Submodule.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact hword v.val)
  have hfg : (degreeFiltration K L N).FG := by
    rw [PBW.degreeFiltration_eq_orderedDegreeSpan b N]
    exact Submodule.fg_span
      (((List.finite_length_le (Fin d) N).preimage Subtype.val_injective.injOn).image _)
  rw [Module.finite_def, ← Submodule.range_mkQ, LinearMap.range_eq_map, ← htop,
    Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
  exact hfg.map _

private theorem adoUEA_lift_preserves
    {K L V : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    (W : LieSubmodule K L V) (u : adoUEA K L) {v : V} (hv : v ∈ W) :
    UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L V) u v ∈ W := by
  induction u using UniversalEnvelopingAlgebra.induction K L generalizing v with
  | algebraMap r => simpa using W.smul_mem r hv
  | ι x => simpa using W.lie_mem hv
  | mul x y hx hy => simpa using hx (hy hv)
  | add x y hx hy => simpa using W.add_mem (hx hv) (hy hv)

private theorem adoTwoSidedSpan_lowers_lcs
    {K L V : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    (I : LieIdeal K L) (S : Set (adoUEA K L))
    (hS : ∀ s ∈ S, ∀ j v, v ∈ I.lcs V j →
      UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L V) s v ∈
        I.lcs V (j + 1))
    {t : adoUEA K L} (ht : t ∈ TwoSidedIdeal.span S) (j : ℕ) {v : V}
    (hv : v ∈ I.lcs V j) :
    UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L V) t v ∈
      I.lcs V (j + 1) := by
  let φ := UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L V)
  refine TwoSidedIdeal.span_induction (p := fun t _ =>
      ∀ j v, v ∈ I.lcs V j → φ t v ∈ I.lcs V (j + 1))
      ?_ ?_ ?_ ?_ ?_ ?_ ht j v hv
  · intro s hs
    exact hS s hs
  · simp
  · intro x y _ _ hx hy j v hv
    simpa using (I.lcs V (j + 1)).add_mem (hx j v hv) (hy j v hv)
  · intro x _ hx j v hv
    simpa using (I.lcs V (j + 1)).neg_mem (hx j v hv)
  · intro a x _ hx j v hv
    rw [map_mul, Module.End.mul_apply]
    change φ a (φ x v) ∈ I.lcs V (j + 1)
    exact adoUEA_lift_preserves (I.lcs V (j + 1)) a (hx j v hv)
  · intro b x _ hx j v hv
    rw [map_mul, Module.End.mul_apply]
    change φ x (φ b v) ∈ I.lcs V (j + 1)
    exact hx j (φ b v) (adoUEA_lift_preserves (I.lcs V j) b hv)

private theorem adoIdealPower_lowers_lcs
    {K L V : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    (I : LieIdeal K L) (S : Set (adoUEA K L))
    (hS : ∀ s ∈ S, ∀ j v, v ∈ I.lcs V j →
      UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L V) s v ∈
        I.lcs V (j + 1))
    (k j : ℕ) {t : adoUEA K L}
    (ht : t ∈ (TwoSidedIdeal.span S).asIdeal ^ k) {v : V}
    (hv : v ∈ I.lcs V j) :
    UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L V) t v ∈
      I.lcs V (j + k) := by
  let φ := UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L V)
  induction k generalizing t j v with
  | zero =>
      simpa using adoUEA_lift_preserves (I.lcs V j) t hv
  | succ k ih =>
      rw [Ideal.IsTwoSided.pow_succ] at ht
      refine Submodule.mul_induction_on ht ?_ ?_
      · intro x hx y hy
        rw [map_mul, Module.End.mul_apply]
        change φ x (φ y v) ∈ I.lcs V (j + (k + 1))
        have hyv := ih j hy hv
        have hxv := adoTwoSidedSpan_lowers_lcs I S hS
          (TwoSidedIdeal.mem_asIdeal.mp hx) (j + k) hyv
        simpa [Nat.add_assoc] using hxv
      · intro x y hx hy
        simpa using (I.lcs V (j + (k + 1))).add_mem hx hy

private theorem adoIdealPower_le_ker_lift
    {K L V : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    (I : LieIdeal K L) (S : Set (adoUEA K L))
    (hS : ∀ s ∈ S, ∀ j v, v ∈ I.lcs V j →
      UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L V) s v ∈
        I.lcs V (j + 1))
    (k : ℕ) (hk : I.lcs V k = ⊥) :
    (((TwoSidedIdeal.span S).asIdeal ^ k : Ideal (adoUEA K L)) :
      Submodule (adoUEA K L) (adoUEA K L)).restrictScalars K ≤
        LinearMap.ker (UniversalEnvelopingAlgebra.lift K
          (LieModule.toEnd K L V)).toLinearMap := by
  intro t ht
  rw [LinearMap.mem_ker]
  ext v
  rw [LinearMap.zero_apply]
  have h := adoIdealPower_lowers_lcs I S hS k 0 ht (v := v)
    (by simp [LieIdeal.lcs_zero])
  simpa [hk] using h

private theorem adoDerivation_pow_mul_eq_zero
    {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (d : Module.End K A) (hd : ∀ x y, d (x * y) = x * d y + d x * y)
    {x y : A} {a b : ℕ} (hx : (d ^ a) x = 0) (hy : (d ^ b) y = 0) :
    (d ^ (a + b)) (x * y) = 0 := by
  induction h : a + b using Nat.strong_induction_on generalizing a b x y with
  | ind n ih =>
      subst n
      obtain rfl | a := a
      · simp [show x = 0 by simpa using hx]
      obtain rfl | b := b
      · simp [show y = 0 by simpa using hy]
      have h₁ := ih (a + 1 + b) (by omega) (y := d y) hx
        (by simpa [pow_succ, mul_apply_eq_comp] using hy) rfl
      have h₂ := ih (a + (b + 1)) (by omega) (x := d x)
        (by simpa [pow_succ, mul_apply_eq_comp] using hx) hy rfl
      rw [← add_assoc, pow_succ, mul_apply_eq_comp, hd, map_add, h₁,
        show a + 1 + b = a + (b + 1) by omega, h₂, add_zero]

private theorem adoUEA_derivation_locallyNilpotent
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (D : Module.End K L) (d : Module.End K (adoUEA K L))
    (hd : ∀ u v, d (u * v) = u * d v + d u * v)
    (hι : ∀ x, d (UniversalEnvelopingAlgebra.ι K x) =
      UniversalEnvelopingAlgebra.ι K (D x))
    (hD : IsNilpotent D) (u : adoUEA K L) :
    ∃ n, (d ^ n) u = 0 := by
  have hιpow (n : ℕ) (x : L) :
      (d ^ n) (UniversalEnvelopingAlgebra.ι K x) =
        UniversalEnvelopingAlgebra.ι K ((D ^ n) x) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_apply_eq_comp, hι, ih, pow_succ, mul_apply_eq_comp]
  obtain ⟨r, hr⟩ := hD
  induction u using UniversalEnvelopingAlgebra.induction K L with
  | algebraMap c => exact ⟨1, by rw [pow_one, adoDerivation_algebraMap d hd]⟩
  | ι x => exact ⟨r, by rw [hιpow, hr, LinearMap.zero_apply, map_zero]⟩
  | mul x y hx hy =>
      obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro hx hy
      exact ⟨a + b, adoDerivation_pow_mul_eq_zero d hd ha hb⟩
  | add x y hx hy =>
      obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro hx hy
      exact ⟨a + b, by rw [map_add, Module.End.pow_map_zero_of_le (by omega) ha,
        Module.End.pow_map_zero_of_le (by omega) hb, add_zero]⟩

private theorem adoUEA_derivation_mem_ideal
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (d : Module.End K (adoUEA K L))
    (hd : ∀ u v, d (u * v) = u * d v + d u * v)
    (T : Ideal (adoUEA K L)) [T.IsTwoSided]
    (hι : ∀ x, d (UniversalEnvelopingAlgebra.ι K x) ∈ T)
    (u : adoUEA K L) : d u ∈ T := by
  induction u using UniversalEnvelopingAlgebra.induction K L with
  | algebraMap c => rw [adoDerivation_algebraMap d hd]; exact T.zero_mem
  | ι x => exact hι x
  | mul x y hx hy =>
      rw [hd]
      exact T.add_mem (T.mul_mem_left _ hy) (T.mul_mem_right _ hx)
  | add x y hx hy =>
      rw [map_add]
      exact T.add_mem hx hy

private theorem adoUEA_derivation_preserves_idealPower
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (d : Module.End K (adoUEA K L))
    (hd : ∀ u v, d (u * v) = u * d v + d u * v)
    (T : Ideal (adoUEA K L)) [T.IsTwoSided]
    (hT : ∀ u, d u ∈ T) (k : ℕ) {u : adoUEA K L} (hu : u ∈ T ^ k) :
    d u ∈ T ^ k := by
  induction k generalizing u with
  | zero =>
      rw [Submodule.pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  | succ k ih =>
      rw [Ideal.IsTwoSided.pow_succ] at hu ⊢
      refine Submodule.mul_induction_on hu ?_ ?_
      · intro x hx y hy
        rw [hd]
        exact Submodule.add_mem _
          (Submodule.mul_mem_mul hx (ih hy))
          (Submodule.mul_mem_mul (hT x) hy)
      · intro x y hx hy
        simpa using Submodule.add_mem _ hx hy

private theorem adoQuotient_end_isNilpotent
    {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    (d : Module.End K M) (P : Submodule K M) (hP : P ≤ P.comap d)
    [Module.Finite K (M ⧸ P)]
    (hlocal : ∀ x, ∃ n, (d ^ n) x = 0) :
    IsNilpotent (P.mapQ P d hP) := by
  refine Module.End.isNilpotent_iff_of_finite.mpr ?_
  intro q
  induction q using Quotient.inductionOn' with
  | _ x =>
      obtain ⟨n, hn⟩ := hlocal x
      refine ⟨n, ?_⟩
      rw [← P.mapQ_pow]
      change (Submodule.Quotient.mk ((d ^ n) x) : M ⧸ P) = 0
      rw [hn]
      rfl

private def adoQuotientRepresentation
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M]
    (ρ : L →ₗ⁅K⁆ Module.End K M) (P : Submodule K M)
    (hP : ∀ x, P ≤ P.comap (ρ x)) :
    L →ₗ⁅K⁆ Module.End K (M ⧸ P) where
  toLinearMap :=
    { toFun := fun x => P.mapQ P (ρ x) (hP x)
      map_add' := by
        intro x y
        ext m
        change (Submodule.Quotient.mk (ρ (x + y) m) : M ⧸ P) =
          Submodule.Quotient.mk (ρ x m) + Submodule.Quotient.mk (ρ y m)
        simp
      map_smul' := by
        intro c x
        ext m
        change (Submodule.Quotient.mk (ρ (c • x) m) : M ⧸ P) =
          c • Submodule.Quotient.mk (ρ x m)
        simp }
  map_lie' := by
    intro x y
    ext m
    change (Submodule.Quotient.mk (ρ ⁅x, y⁆ m) : M ⧸ P) =
      Submodule.Quotient.mk (ρ x (ρ y m)) -
        Submodule.Quotient.mk (ρ y (ρ x m))
    rw [LieHom.map_lie ρ]
    change Submodule.Quotient.mk ((ρ x (ρ y m)) - (ρ y (ρ x m))) = _
    rfl

private noncomputable def adoSemidirectEquivOfIsCompl
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (H : LieSubalgebra K L)
    (hc : IsCompl I.toSubmodule H.toSubmodule) :
    (I ⋊⁅(adoIdealAd I).comp H.incl⁆ H) ≃ₗ⁅K⁆ L where
  __ := (LieAlgebra.SemiDirectSum.toProdl ((adoIdealAd I).comp H.incl)).trans
    (I.toSubmodule.prodEquivOfIsCompl H.toSubmodule hc)
  map_lie' := by
    intro x y
    change
      (⁅(x.left : L), (y.left : L)⁆ + ⁅(x.right : L), (y.left : L)⁆ -
          ⁅(y.right : L), (x.left : L)⁆ : L) + ⁅(x.right : L), (y.right : L)⁆ =
        ⁅(x.left : L) + x.right, (y.left : L) + y.right⁆
    simp only [lie_add, add_lie]
    have hskew : -⁅(y.right : L), (x.left : L)⁆ =
        ⁅(x.left : L), (y.right : L)⁆ := by
      rw [lie_skew]
    rw [sub_eq_add_neg, hskew]
    abel

private theorem adoLieModule_isNilpotent_of_submodule_quotient
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (P : LieSubmodule K L M)
    (hP : LieModule.IsNilpotent L P)
    (hquot : LieModule.IsNilpotent L (M ⧸ P)) :
    LieModule.IsNilpotent L M := by
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff K L (M ⧸ P)).mp hquot
  obtain ⟨j, hj⟩ := (LieSubmodule.isNilpotent_iff_exists_lcs_eq_bot P).mp hP
  have hkP : LieModule.lowerCentralSeries K L M k ≤ P := by
    intro m hm
    have hmap := LieModule.map_lowerCentralSeries_le k (LieSubmodule.Quotient.mk' P)
      (LieSubmodule.mem_map_of_mem hm)
    rw [hk, LieSubmodule.mem_bot] at hmap
    exact (LieSubmodule.Quotient.mk_eq_zero (N := P)).mp hmap
  have hstep : ∀ i, LieModule.lowerCentralSeries K L M (k + i) ≤ P.lcs i := by
    intro i
    induction i with
    | zero => simpa using hkP
    | succ i ih =>
      rw [← add_assoc, LieModule.lowerCentralSeries_succ, LieSubmodule.lcs_succ]
      exact LieSubmodule.mono_lie_right _ ih
  rw [LieModule.isNilpotent_iff K L M]
  exact ⟨k + j, le_bot_iff.mp (hj ▸ hstep j)⟩

private theorem adoNilpotent_of_codim_one_extension
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M]
    (A : LieIdeal K L) (h : L)
    (hdecomp : ∀ x : L, ∃ a : A, ∃ c : K, x = a.1 + c • h)
    (hA : LieModule.IsNilpotent A M)
    (hh : IsNilpotent (LieModule.toEnd K L M h)) :
    LieModule.IsNilpotent L M := by
  classical
  by_cases hM : Subsingleton M
  · let _ : Subsingleton M := hM
    infer_instance
  · let _ : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM
    let F : LieSubmodule K L M := A.lcs M 1
    have hFne : F ≠ ⊤ := by
      intro hF
      obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff K A M).mp hA
      have hk' : A.lcs M k = ⊥ := by
        rw [← LieSubmodule.toSubmodule_inj, LieIdeal.coe_lcs_eq, hk]
        rfl
      have hall : ∀ n, A.lcs M n = ⊤ := by
        intro n
        induction n with
        | zero => simp [LieIdeal.lcs_zero]
        | succ n ih =>
            rw [show n + 1 = n.succ by rfl, LieIdeal.lcs_succ, ih]
            simpa [F] using hF
      have := (hall k).symm.trans hk'
      exact bot_ne_top this.symm
    have hfin : Module.finrank K F < Module.finrank K M :=
      Submodule.finrank_lt (by
        intro htop
        apply hFne
        rw [← LieSubmodule.toSubmodule_inj]
        exact htop)
    have hAF : LieModule.IsNilpotent A F := by
      rw [LieModule.isNilpotent_iff_forall' (R := K)] at hA ⊢
      intro a
      exact Module.End.isNilpotent.restrict
        (fun _ hm => F.lie_mem hm) (hA a)
    have hhF : IsNilpotent (LieModule.toEnd K L F h) := by
      exact Module.End.isNilpotent.restrict (fun _ hm => F.lie_mem hm) hh
    have hFL : LieModule.IsNilpotent L F :=
      adoNilpotent_of_codim_one_extension A h hdecomp hAF hhF
    have hpres : F.toSubmodule ≤
        F.toSubmodule.comap (LieModule.toEnd K L M h) := fun _ hm => F.lie_mem hm
    have hhquot : IsNilpotent (LieModule.toEnd K L (M ⧸ F) h) := by
      exact Module.End.IsNilpotent.mapQ hpres hh
    have hquot : LieModule.IsNilpotent L (M ⧸ F) := by
      rw [LieModule.isNilpotent_iff_forall' (R := K)]
      intro x
      obtain ⟨a, c, rfl⟩ := hdecomp x
      have ha0 : LieModule.toEnd K L (M ⧸ F) a.1 = 0 := by
        ext q
        induction q using Quotient.inductionOn' with
        | _ m =>
            rw [LinearMap.zero_apply]
            change (Submodule.Quotient.mk ⁅a.1, m⁆ : M ⧸ F) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            change ⁅a.1, m⁆ ∈ F
            rw [show F = ⁅A, (⊤ : LieSubmodule K L M)⁆ from by
              simp [F, LieIdeal.lcs_succ]]
            exact LieSubmodule.lie_mem_lie a.2 (LieSubmodule.mem_top m)
      rw [map_add, map_smul, ha0, zero_add]
      exact hhquot.smul c
    exact adoLieModule_isNilpotent_of_submodule_quotient F hFL hquot
termination_by Module.finrank K M
decreasing_by exact hfin

open LieAlgebra
open scoped TensorProduct

private def adoRestrictIdeal
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M]
    (N : LieSubmodule K L M) (I : LieIdeal K L) : LieSubmodule K I M where
  carrier := N
  add_mem' := N.add_mem'
  zero_mem' := N.zero_mem'
  smul_mem' := N.smul_mem'
  lie_mem hm := N.lie_mem hm

private abbrev adoCommutatorIdeal
    {K G : Type*} [CommRing K] [LieRing G] [LieAlgebra K G]
    (I : LieIdeal K G) : LieIdeal K G :=
  ⁅(⊤ : LieIdeal K G), I⁆

private theorem adoCommutator_weightSpace_le_maxTriv
    {K G M : Type*} [Field K] [CharZero K] [LieRing G] [LieAlgebra K G]
    [AddCommGroup M] [Module K M] [LieRingModule G M] [LieModule K G M]
    [Module.Finite K M]
    (I : LieIdeal K G) (χ : Module.Dual K I) :
    adoRestrictIdeal (LieModule.weightSpaceOfIsLieTower K M χ) (adoCommutatorIdeal I) ≤
      LieModule.maxTrivSubmodule K (adoCommutatorIdeal I) M := by
  intro m hm
  rw [LieModule.mem_maxTrivSubmodule]
  intro x
  change m ∈ LieModule.weightSpace M χ at hm
  have hm' : ∀ a : I, ⁅a.1, m⁆ = χ a • m := by
    simpa [LieModule.mem_weightSpace] using hm
  have hzm (z : G) : ⁅z, m⁆ ∈ LieModule.weightSpace M χ := by
    exact (LieModule.weightSpaceOfIsLieTower K M χ).lie_mem hm
  have hgenerator (z : G) (a : I) : ⁅⁅z, a.1⁆, m⁆ = 0 := by
    rw [lie_lie, hm' a, lie_smul]
    have ha : ⁅a.1, ⁅z, m⁆⁆ = χ a • ⁅z, m⁆ := by
      exact (LieModule.mem_weightSpace χ _).mp (hzm z) a
    rw [ha, sub_self]
  let f : G →ₗ[K] M :=
    (LinearMap.applyₗ (R := K) m).comp (LieModule.toEnd K G M).toLinearMap
  have hle : (adoCommutatorIdeal I : Submodule K G) ≤ LinearMap.ker f := by
    rw [show (adoCommutatorIdeal I : Submodule K G) =
        Submodule.span K {y | ∃ (z : (⊤ : LieIdeal K G)) (a : I), ⁅z.1, a.1⁆ = y} from
      LieSubmodule.lieIdeal_oper_eq_linear_span (I : LieSubmodule K G G)
        (⊤ : LieIdeal K G)]
    apply Submodule.span_le.mpr
    rintro y ⟨z, a, rfl⟩
    exact hgenerator z.1 a
  have hxker := hle x.2
  change f x.1 = 0 at hxker
  simpa [f, LieModule.toEnd_apply_apply] using hxker

private theorem adoCommutator_acts_nilpotently_algClosed
    (K G M : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing G] [LieAlgebra K G]
    [AddCommGroup M] [Module K M] [LieRingModule G M] [LieModule K G M]
    [Module.Finite K M] (I : LieIdeal K G) [LieAlgebra.IsSolvable I] :
    LieModule.IsNilpotent (adoCommutatorIdeal I) M := by
  classical
  by_cases hM : Subsingleton M
  · let _ : Subsingleton M := hM
    infer_instance
  · let _ : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM
    obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable K I M
    let W : LieSubmodule K G M := LieModule.weightSpaceOfIsLieTower K M χ
    by_cases hW : W = ⊤
    · have htop : LieModule.maxTrivSubmodule K (adoCommutatorIdeal I) M = ⊤ := by
        rw [← top_le_iff]
        intro m hm
        apply adoCommutator_weightSpace_le_maxTriv I χ
        change m ∈ W
        rw [hW]
        exact LieSubmodule.mem_top m
      let _ : LieModule.IsTrivial (adoCommutatorIdeal I) M :=
        (LieModule.isTrivial_iff_max_triv_eq_top K (adoCommutatorIdeal I) M).mpr htop
      infer_instance
    · have hfin : Module.finrank K (M ⧸ W) < Module.finrank K M := by
        rw [← Submodule.finrank_quotient_add_finrank W.toSubmodule]
        exact Nat.lt_add_of_pos_right
          ((Module.finrank_pos_iff_of_free K W).mpr hχ)
      have hquot : LieModule.IsNilpotent (adoCommutatorIdeal I) (M ⧸ W) :=
        adoCommutator_acts_nilpotently_algClosed K G (M ⧸ W) I
      apply LieModule.nilpotentOfNilpotentQuotient K (adoCommutatorIdeal I) M
          (N := adoRestrictIdeal W (adoCommutatorIdeal I))
      · exact adoCommutator_weightSpace_le_maxTriv (M := M) I χ
      · exact hquot
termination_by Module.finrank K M
decreasing_by exact hfin

private theorem adoCommutator_acts_nilpotently
    {K G M : Type*} [Field K] [CharZero K]
    [LieRing G] [LieAlgebra K G]
    [AddCommGroup M] [Module K M] [LieRingModule G M] [LieModule K G M]
    [Module.Finite K M] (I : LieIdeal K G) [LieAlgebra.IsSolvable I] :
    LieModule.IsNilpotent (adoCommutatorIdeal I) M := by
  set A := AlgebraicClosure (FractionRing K)
  have _i : FaithfulSMul K A := FaithfulSMul.trans K (FractionRing K) A
  let IA : LieIdeal A (A ⊗[K] G) := I.baseChange A
  let _ : LieAlgebra.IsSolvable IA := by
    obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable K I
    apply LieAlgebra.IsSolvable.mk (R := A)
    rw [LieIdeal.derivedSeries_eq_bot_iff,
      LieAlgebra.derivedSeriesOfIdeal_baseChange]
    · have hk' : LieAlgebra.derivedSeriesOfIdeal K G k I = ⊥ :=
        (I.derivedSeries_eq_bot_iff k).mp hk
      rw [hk', LieSubmodule.baseChange_bot]
  have nilp_ext : LieModule.IsNilpotent
      (adoCommutatorIdeal IA) (A ⊗[K] M) :=
    adoCommutator_acts_nilpotently_algClosed A (A ⊗[K] G) (A ⊗[K] M) IA
  rw [LieModule.isNilpotent_iff_forall' (R := K)]
  rw [LieModule.isNilpotent_iff_forall' (R := A)] at nilp_ext
  intro ⟨x, hx⟩
  have hx_ext : 1 ⊗ₜ[K] x ∈ adoCommutatorIdeal IA := by
    have hIA : adoCommutatorIdeal IA = (adoCommutatorIdeal I).baseChange A := by
      dsimp [IA, adoCommutatorIdeal]
      rw [LieSubmodule.lie_baseChange, LieSubmodule.baseChange_top]
    rw [hIA]
    exact LieSubmodule.tmul_mem_baseChange_of_mem 1 hx
  have hbc_inj : Function.Injective (Module.End.baseChangeHom K A M) :=
    LinearMap.baseChangeHom_injective K M A
  have aux : (LieModule.toEnd K (adoCommutatorIdeal I) M ⟨x, hx⟩).baseChangeHom K A M =
      (LieModule.toEnd K G M x).baseChange A := rfl
  rw [← IsNilpotent.map_iff hbc_inj, aux, ← LieModule.toEnd_baseChange]
  exact nilp_ext ⟨_, hx_ext⟩

/-- Let `K` be a field of characteristic zero, `G` a finite-dimensional Lie algebra over `K` and
`I` a solvable ideal of `G`. Then the ideal `⁅G, I⁆ + Z(G)` is nilpotent as a Lie algebra. -/
private theorem adoCommutator_add_center_isNilpotent
    {K G : Type*} [Field K] [CharZero K]
    [LieRing G] [LieAlgebra K G] [Module.Finite K G]
    (I : LieIdeal K G) [LieAlgebra.IsSolvable I] :
    LieRing.IsNilpotent (adoCommutatorIdeal I + LieAlgebra.center K G : LieIdeal K G) := by
  rw [LieAlgebra.isNilpotent_iff_forall (R := K)]
  intro x
  apply LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad
    ((adoCommutatorIdeal I + LieAlgebra.center K G : LieIdeal K G) : LieSubalgebra K G)
  obtain ⟨j, hj, z, hz, hjz⟩ := Submodule.mem_sup.mp x.2
  have had : LieAlgebra.ad K G x.1 = LieAlgebra.ad K G j := by
    ext y
    have hzy : ⁅z, y⁆ = 0 := by
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule K G G z).mp hz y, neg_zero]
    simp [← hjz, hzy]
  rw [had]
  exact (LieModule.isNilpotent_iff_forall' (R := K)).mp
    (adoCommutator_acts_nilpotently (M := G) I) ⟨j, hj⟩

/-- Let `A` and `N` be ideals of a Lie algebra over a commutative ring, with `N` nilpotent as a
Lie algebra. Then the ideal of `A` consisting of its elements in `N` is nilpotent as a Lie
algebra. -/
private theorem adoComap_isNilpotent
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (A N : LieIdeal K L) [LieRing.IsNilpotent N] : LieRing.IsNilpotent (N.comap A.incl) := by
  let f : N.comap A.incl →ₗ⁅K⁆ N :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      map_lie' := by intros; rfl }
  exact Function.Injective.lieAlgebra_isNilpotent (f := f) fun x y hxy =>
    Subtype.ext (Subtype.ext (congrArg (fun z : N => (z.1 : L)) hxy))

private theorem adoDirectSum_isNilpotent
    {K L V W : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : L →ₗ⁅K⁆ Module.End K V) (σ : L →ₗ⁅K⁆ Module.End K W)
    {x : L} (hρ : IsNilpotent (ρ x)) (hσ : IsNilpotent (σ x)) :
    IsNilpotent (adoDirectSum ρ σ x) := by
  obtain ⟨a, ha⟩ := hρ
  obtain ⟨b, hb⟩ := hσ
  refine ⟨a + b, ?_⟩
  have ha' : ρ x ^ (a + b) = 0 := by
    rw [pow_add, ha, zero_mul]
  have hb' : σ x ^ (a + b) = 0 := by
    rw [pow_add, hb, mul_zero]
  change ((LinearMap.prodMapAlgHom K V W) (ρ x, σ x)) ^ (a + b) = 0
  rw [← map_pow]
  have hp : (ρ x, σ x) ^ (a + b) = 0 := by
    ext <;> simp [ha', hb']
  rw [hp, map_zero]

private def adoLineSubalgebra
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] (h : L) :
    LieSubalgebra K L where
  toSubmodule := K ∙ h
  lie_mem' := by
    intro x y hx hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp

private theorem adoCoatom_decomp
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (A : LieIdeal K L) (hA : IsCoatom A.toSubmodule) (h : L) (hh : h ∉ A) :
    ∀ x : L, ∃ a : A, ∃ c : K, x = a.1 + c • h := by
  intro x
  have hc : IsCompl A.toSubmodule (K ∙ h) :=
    Submodule.isCompl_span_singleton_of_isCoatom_of_notMem hA hh
  obtain ⟨a, z, ha, hz, rfl⟩ :=
    Submodule.codisjoint_iff_exists_add_eq.mp hc.codisjoint x
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨⟨a, ha⟩, c, rfl⟩

/-- Let `H` act on a Lie algebra `I` over a commutative ring by derivations through `ψ`. In the
representation of the semidirect sum on the enveloping algebra of `I`, an element `a` of `I`
acts by left multiplication by its image. -/
private theorem adoSemidirectRepresentation_left
    {K I H : Type*} [CommRing K] [LieRing I] [LieAlgebra K I]
    [LieRing H] [LieAlgebra K H] (ψ : H →ₗ⁅K⁆ LieDerivation K I I) (a : I) :
    adoSemidirectRepresentation ψ ⟨a, 0⟩ = Algebra.lmul K (adoUEA K I) (ι K a) := by
  ext u
  change ι K a * u + adoExtendDerivationHom (ψ 0) u = ι K a * u
  simp

private theorem adoSemidirectRepresentation_preserves_ideal
    {K I H : Type*} [CommRing K] [LieRing I] [LieAlgebra K I]
    [LieRing H] [LieAlgebra K H] (ψ : H →ₗ⁅K⁆ LieDerivation K I I)
    (Q : Ideal (adoUEA K I))
    (hQ : ∀ h u, u ∈ Q → adoExtendDerivation (ψ h) u ∈ Q) (x : I ⋊⁅ψ⁆ H) :
    (Q : Submodule (adoUEA K I) (adoUEA K I)).restrictScalars K ≤
      ((Q : Submodule (adoUEA K I) (adoUEA K I)).restrictScalars K).comap
        (adoSemidirectRepresentation ψ x) := by
  intro u hu
  change UniversalEnvelopingAlgebra.ι K x.left * u +
      adoExtendDerivation (ψ x.right) u ∈ Q
  exact Q.add_mem (Q.mul_mem_left _ hu) (hQ x.right u hu)

private theorem adoSemidirectQuotient_faithful_left
    {K I H V : Type*} [CommRing K] [LieRing I] [LieAlgebra K I]
    [LieRing H] [LieAlgebra K H]
    [AddCommGroup V] [Module K V]
    (ψ : H →ₗ⁅K⁆ LieDerivation K I I)
    (ρ : I →ₗ⁅K⁆ Module.End K V) (hρ : ∀ a, ρ a = 0 → a = 0)
    (Q : Ideal (adoUEA K I))
    (hQker :
      (Q : Submodule (adoUEA K I) (adoUEA K I)).restrictScalars K ≤
        LinearMap.ker (UniversalEnvelopingAlgebra.lift K ρ).toLinearMap)
    (hQ : ∀ h u, u ∈ Q → adoExtendDerivation (ψ h) u ∈ Q)
    (a : I)
    (ha : adoQuotientRepresentation (adoSemidirectRepresentation ψ)
      ((Q : Submodule (adoUEA K I) (adoUEA K I)).restrictScalars K)
      (adoSemidirectRepresentation_preserves_ideal ψ Q hQ) ⟨a, 0⟩ = 0) :
    a = 0 := by
  have ha1 := (Submodule.Quotient.mk_eq_zero _).mp
    (LinearMap.congr_fun ha (Submodule.Quotient.mk (1 : adoUEA K I)))
  rw [adoSemidirectRepresentation_left] at ha1
  have hzero : UniversalEnvelopingAlgebra.lift K ρ (ι K a * 1) = 0 := hQker ha1
  rw [mul_one, lift_ι_apply] at hzero
  exact hρ a hzero

private theorem adoSemidirectQuotient_left_isNilpotent
    {K I H : Type*} [CommRing K] [LieRing I] [LieAlgebra K I]
    [LieRing H] [LieAlgebra K H] (ψ : H →ₗ⁅K⁆ LieDerivation K I I)
    (Q : Ideal (adoUEA K I)) [Q.IsTwoSided]
    (hQ : ∀ h u, u ∈ Q → adoExtendDerivation (ψ h) u ∈ Q)
    (a : I) (k : ℕ) (hpow : (UniversalEnvelopingAlgebra.ι K a) ^ k ∈ Q) :
    IsNilpotent
      (adoQuotientRepresentation (adoSemidirectRepresentation ψ)
        ((Q : Submodule (adoUEA K I) (adoUEA K I)).restrictScalars K)
        (adoSemidirectRepresentation_preserves_ideal ψ Q hQ) ⟨a, 0⟩) := by
  refine ⟨k, ?_⟩
  ext u
  change (Submodule.mapQ _ _ (adoSemidirectRepresentation ψ ⟨a, 0⟩)
    (adoSemidirectRepresentation_preserves_ideal ψ Q hQ _) ^ k) _ = 0
  rw [← Submodule.mapQ_pow]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  rw [adoSemidirectRepresentation_left, ← map_pow]
  exact Q.mul_mem_right u hpow

private theorem adoSemidirectQuotient_right_isNilpotent
    {K I H : Type*} [CommRing K] [LieRing I] [LieAlgebra K I]
    [LieRing H] [LieAlgebra K H] (ψ : H →ₗ⁅K⁆ LieDerivation K I I)
    (Q : Ideal (adoUEA K I))
    (hQ : ∀ h u, u ∈ Q → adoExtendDerivation (ψ h) u ∈ Q)
    [Module.Finite K (adoUEA K I ⧸
      (Q : Submodule (adoUEA K I) (adoUEA K I)).restrictScalars K)]
    (h : H) (hD : IsNilpotent (ψ h).toLinearMap) :
    IsNilpotent
      (adoQuotientRepresentation (adoSemidirectRepresentation ψ)
        ((Q : Submodule (adoUEA K I) (adoUEA K I)).restrictScalars K)
        (adoSemidirectRepresentation_preserves_ideal ψ Q hQ) ⟨0, h⟩) := by
  have hrep : adoSemidirectRepresentation ψ ⟨0, h⟩ = adoExtendDerivation (ψ h) := by
    ext u
    change ι K 0 * u + adoExtendDerivation (ψ h) u = adoExtendDerivation (ψ h) u
    simp
  refine adoQuotient_end_isNilpotent _ _
    (adoSemidirectRepresentation_preserves_ideal ψ Q hQ _) ?_
  rw [hrep]
  exact adoUEA_derivation_locallyNilpotent (ψ h).toLinearMap (adoExtendDerivation (ψ h))
    (adoExtendDerivation_mul (ψ h)) (adoExtendDerivation_ι (ψ h)) hD

/-- Let `K` be a commutative ring, `Q` an ideal of the enveloping algebra of a Lie algebra `L`
over `K`, and `p` a monic polynomial of degree `B + 1` whose value at `ι x` lies in `Q`. Then
`ι x ^ (B + 1)` lies in `Q` modulo elements of filtration degree at most `B`. -/
private theorem adoPow_mem_of_aeval_monic_mem
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (Q : Ideal (adoUEA K L)) (x : L) (p : Polynomial K) (hp : p.Monic) {B : ℕ}
    (hB : p.natDegree = B + 1) (hrel : Polynomial.aeval (ι K x) p ∈ Q) :
    ι K x ^ (B + 1) ∈
      (Q : Submodule (adoUEA K L) (adoUEA K L)).restrictScalars K ⊔ degreeFiltration K L B := by
  have hlow : ∑ j ∈ Finset.range (B + 1), p.coeff j • ι K x ^ j ∈ degreeFiltration K L B := by
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨List.replicate j x, ?_, by simp [word]⟩)
    simpa [Nat.lt_succ_iff] using hj
  have heval : ι K x ^ (B + 1) = Polynomial.aeval (ι K x) p -
      ∑ j ∈ Finset.range (B + 1), p.coeff j • ι K x ^ j := by
    rw [Polynomial.aeval_eq_sum_range, hB, Finset.sum_range_succ, ← hB, hp.coeff_natDegree,
      one_smul, add_sub_cancel_left]
  rw [heval]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left hrel) (Submodule.mem_sup_right hlow)

private theorem adoIdeal_exists_coatom
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (N : LieIdeal K L)
    (hderived : (LieAlgebra.derivedSeries K L 1 : Submodule K L) ≤ N.toSubmodule)
    (hN : N ≠ ⊤) :
    ∃ (A : LieIdeal K L), IsCoatom A.toSubmodule ∧ N ≤ A ∧
      ∃ h : L, h ∉ A := by
  have hN' : N.toSubmodule ≠ ⊤ := by
    intro h
    apply hN
    rw [← LieSubmodule.toSubmodule_inj]
    exact h
  obtain htop | ⟨A, hA, hNA⟩ := eq_top_or_exists_le_coatom N.toSubmodule
  · exact (hN' htop).elim
  lift A to LieIdeal K L
  · intro x y hy
    exact hNA (hderived (LieSubmodule.lie_mem_lie
      (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)))
  obtain ⟨h, -, hh⟩ := SetLike.exists_of_lt hA.lt_top
  exact ⟨A, hA, hNA, h, hh⟩

/-- Let `I` be a finite-dimensional Lie algebra over a field `K` acting on $K^n$, with every
element of a Lie ideal `N` acting nilpotently. Then there is a two-sided ideal `J` of the
enveloping algebra containing the image of `N` such that some power of `J` annihilates $K^n$
and has finite codimension over `K`. -/
private theorem adoUEA_exists_finite_quotient
    {K I : Type*} [instK : Field K] [instI : LieRing I] [instAlg : LieAlgebra K I]
    [instFin : Module.Finite K I] {n : ℕ} (N : LieIdeal K I)
    (ρ₀ : I →ₗ⁅K⁆ Module.End K (Fin n → K)) (hnil₀ : ∀ x : N, IsNilpotent (ρ₀ x.1)) :
    ∃ (J : TwoSidedIdeal (adoUEA K I)) (k : ℕ),
      let T := J.asIdeal
      let Q : Ideal (adoUEA K I) := T ^ k
      let qK := (Q : Submodule (adoUEA K I) (adoUEA K I)).restrictScalars K
      (∀ x : N, UniversalEnvelopingAlgebra.ι K x.1 ∈ T) ∧
        qK ≤ LinearMap.ker (UniversalEnvelopingAlgebra.lift K ρ₀).toLinearMap ∧
        Module.Finite K (adoUEA K I ⧸ qK) := by
  classical
  let V := Fin n → K
  let _ : LieRingModule I V := LieRingModule.compLieHom V ρ₀
  let _ : LieModule K I V := LieModule.compLieHom V ρ₀
  have hVnil : LieModule.IsNilpotent N V := by
    rw [LieModule.isNilpotent_iff_forall' (R := K)]
    exact hnil₀
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff K N V).mp hVnil
  let b := Module.finBasis K I
  let p (i : Fin (Module.finrank K I)) : Polynomial K :=
    Polynomial.X * (ρ₀ (b i)).charpoly
  let rel (i : Fin (Module.finrank K I)) : adoUEA K I :=
    Polynomial.aeval (UniversalEnvelopingAlgebra.ι K (b i)) (p i)
  let G : Set (adoUEA K I) :=
    Set.range (fun x : N => UniversalEnvelopingAlgebra.ι K x.1) ∪ Set.range rel
  let T : Ideal (adoUEA K I) := (TwoSidedIdeal.span G).asIdeal
  let Q : Ideal (adoUEA K I) := T ^ k
  have hgenN (x : N) : UniversalEnvelopingAlgebra.ι K x.1 ∈ T :=
    TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (Set.mem_union_left _ ⟨x, rfl⟩))
  have hgenRel (i : Fin (Module.finrank K I)) : rel i ∈ T :=
    TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (Set.mem_union_right _ ⟨i, rfl⟩))
  have hG : ∀ s ∈ G, ∀ j v, v ∈ N.lcs V j →
      UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K I V) s v ∈
        N.lcs V (j + 1) := by
    rintro s (⟨x, rfl⟩ | ⟨i, rfl⟩) j v hv
    · rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      change ⁅x.1, v⁆ ∈ N.lcs V (j + 1)
      rw [LieIdeal.lcs_succ]
      exact LieSubmodule.lie_mem_lie x.2 hv
    · have hzero : UniversalEnvelopingAlgebra.lift K
          (LieModule.toEnd K I V) (rel i) = 0 := by
        dsimp [rel]
        rw [← Polynomial.aeval_algHom_apply,
          UniversalEnvelopingAlgebra.lift_ι_apply]
        change Polynomial.aeval (ρ₀ (b i)) (p i) = 0
        simp [p, LinearMap.aeval_self_charpoly]
      rw [hzero, LinearMap.zero_apply]
      exact (N.lcs V (j + 1)).zero_mem
  have hk' : N.lcs V k = ⊥ := by
    rw [← LieSubmodule.toSubmodule_inj, LieIdeal.coe_lcs_eq]
    exact congrArg LieSubmodule.toSubmodule hk
  refine ⟨TwoSidedIdeal.span G, k, hgenN, adoIdealPower_le_ker_lift N G hG k hk', ?_⟩
  let B := k * (Module.finrank K V + 1)
  have hp (i : Fin (Module.finrank K I)) : (p i).Monic :=
    Polynomial.monic_X.mul (LinearMap.charpoly_monic (ρ₀ (b i)))
  have hdegree (i : Fin (Module.finrank K I)) : (Polynomial.X * p i ^ k).natDegree = B + 1 := by
    rw [Polynomial.natDegree_X_mul ((hp i).pow k).ne_zero, (hp i).natDegree_pow]
    simp [p, B, V, LinearMap.charpoly_natDegree,
      (LinearMap.charpoly_monic (ρ₀ (b i))).ne_zero]
  have hpow (i : Fin (Module.finrank K I)) := adoPow_mem_of_aeval_monic_mem Q (b i)
    (Polynomial.X * p i ^ k) (Polynomial.monic_X.mul ((hp i).pow k)) (hdegree i) (by
      rw [map_mul, map_pow]
      exact Q.mul_mem_left _ (Ideal.pow_mem_pow (hgenRel i) k))
  exact adoQuotient_finite_of_power_relations Q b hpow

/-- Let `L` be a finite-dimensional Lie algebra over a field `K`, let the ideal `A` and the
subalgebra `H` be complementary subspaces, and let `N` be an ideal containing `⁅h, a⁆` for all
`h` in `H` and `a` in `A`. Let `ρ₀` be a representation of `A` on `K^n` with zero kernel in which
the elements of `A` lying in `N` act nilpotently. Then `L` has a representation `ρ` on some `K^m`
that kills no nonzero element of `A`, in which the elements of `A` lying in `N` act nilpotently,
and in which each `h` in `H` with nilpotent adjoint action on `L` acts nilpotently. -/
private theorem adoComplement_representation
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]
    (A N : LieIdeal K L) (H : LieSubalgebra K L) (hc : IsCompl A.toSubmodule H.toSubmodule)
    (hN : ∀ h ∈ H, ∀ a ∈ A, ⁅h, a⁆ ∈ N) {n : ℕ}
    (ρ₀ : A →ₗ⁅K⁆ Module.End K (Fin n → K)) (hρ₀ : ∀ a, ρ₀ a = 0 → a = 0)
    (hnil₀ : ∀ a : A, a.1 ∈ N → IsNilpotent (ρ₀ a)) :
    ∃ (m : ℕ) (ρ : L →ₗ⁅K⁆ Module.End K (Fin m → K)),
      (∀ a ∈ A, ρ a = 0 → a = 0) ∧ (∀ a ∈ A, a ∈ N → IsNilpotent (ρ a)) ∧
        ∀ h ∈ H, IsNilpotent (LieModule.toEnd K L L h) → IsNilpotent (ρ h) := by
  obtain ⟨J, k, hgenN, hQker, hfinite⟩ :=
    adoUEA_exists_finite_quotient (N.comap A.incl) ρ₀ (fun x => hnil₀ x.1 x.2)
  let T := J.asIdeal
  let Q : Ideal (adoUEA K A) := T ^ k
  let ψ : H →ₗ⁅K⁆ LieDerivation K A A := (adoIdealAd A).comp H.incl
  have hT (z : H) : ∀ u, adoExtendDerivation (ψ z) u ∈ T := by
    apply adoUEA_derivation_mem_ideal (adoExtendDerivation (ψ z))
      (adoExtendDerivation_mul (ψ z)) T
    intro a
    rw [adoExtendDerivation_ι]
    exact hgenN ⟨ψ z a, hN z.1 z.2 a.1 a.2⟩
  have hQ : ∀ z u, u ∈ Q → adoExtendDerivation (ψ z) u ∈ Q := fun z u hu =>
    adoUEA_derivation_preserves_idealPower
      (adoExtendDerivation (ψ z)) (adoExtendDerivation_mul (ψ z)) T (hT z) k hu
  let qK := (Q : Submodule (adoUEA K A) (adoUEA K A)).restrictScalars K
  let ρQ : (A ⋊⁅ψ⁆ H) →ₗ⁅K⁆ Module.End K (adoUEA K A ⧸ qK) :=
    adoQuotientRepresentation (adoSemidirectRepresentation ψ) qK
      (adoSemidirectRepresentation_preserves_ideal ψ Q hQ)
  let e : (A ⋊⁅ψ⁆ H) ≃ₗ⁅K⁆ L := adoSemidirectEquivOfIsCompl A H hc
  have heA (a : A) : e.symm a.1 = ⟨a, 0⟩ :=
    e.toLinearEquiv.symm_apply_eq.mpr (add_zero a.1).symm
  have heH (h : H) : e.symm h.1 = ⟨0, h⟩ :=
    e.toLinearEquiv.symm_apply_eq.mpr (zero_add h.1).symm
  obtain ⟨m, ρ, hker, hnil⟩ := ado_transport_fin (ρQ.comp e.symm.toLieHom)
  refine ⟨m, ρ, fun a ha h => ?_, fun a ha haN => hnil a ?_, fun h hh had => hnil h ?_⟩
  · have h' : ρQ (e.symm a) = 0 := hker a h
    rw [heA ⟨a, ha⟩] at h'
    exact congrArg Subtype.val
      (adoSemidirectQuotient_faithful_left ψ ρ₀ hρ₀ Q hQker hQ ⟨a, ha⟩ h')
  · change IsNilpotent (ρQ (e.symm a))
    rw [heA ⟨a, ha⟩]
    exact adoSemidirectQuotient_left_isNilpotent ψ Q hQ _ k
      (Ideal.pow_mem_pow (hgenN ⟨⟨a, ha⟩, haN⟩) k)
  · change IsNilpotent (ρQ (e.symm h))
    rw [heH ⟨h, hh⟩]
    exact adoSemidirectQuotient_right_isNilpotent ψ Q hQ ⟨h, hh⟩
      (Module.End.isNilpotent.restrict (fun _ ha => A.lie_mem ha) had)

/-- Let `L` be a finite-dimensional Lie algebra over a field `K`, let `N ≤ A` be ideals with
`N` containing the first derived ideal of `L` and `A` of codimension one, and let `h` be an
element outside `A`. Let `ρ₀` be a representation of `A` on `K^n` with zero kernel in which the
elements of `A` lying in `N` act nilpotently. Then `L` has a representation on some `K^m` with
zero kernel in which every element of `N` acts nilpotently, and in which `h` acts nilpotently
if its adjoint action on `L` is nilpotent. -/
private theorem adoCoatom_representation
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]
    (A N : LieIdeal K L) (hA : IsCoatom A.toSubmodule) (hNA : N ≤ A)
    (hderived : (LieAlgebra.derivedSeries K L 1 : Submodule K L) ≤ N.toSubmodule)
    {h : L} (hh : h ∉ A) {n : ℕ}
    (ρ₀ : A →ₗ⁅K⁆ Module.End K (Fin n → K)) (hρ₀ : ∀ a, ρ₀ a = 0 → a = 0)
    (hnil₀ : ∀ a : A, a.1 ∈ N → IsNilpotent (ρ₀ a)) :
    ∃ (m : ℕ) (ρ : L →ₗ⁅K⁆ Module.End K (Fin m → K)),
      (∀ x, ρ x = 0 → x = 0) ∧ (∀ x ∈ N, IsNilpotent (ρ x)) ∧
        (IsNilpotent (LieModule.toEnd K L L h) → IsNilpotent (ρ h)) := by
  have hbracket (x y : L) : ⁅x, y⁆ ∈ N :=
    hderived (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y))
  obtain ⟨m, ρL, hρL, hnilA, hnilH⟩ := adoComplement_representation A N
    (adoLineSubalgebra (K := K) h) (Submodule.isCompl_span_singleton_of_isCoatom_of_notMem hA hh)
    (fun x _ y _ => hbracket x y) ρ₀ hρ₀ hnil₀
  let _ : IsLieAbelian (L ⧸ A) := by
    constructor
    intro x y
    obtain ⟨x, rfl⟩ := A.surjective_mkQ x
    obtain ⟨y, rfl⟩ := A.surjective_mkQ y
    rw [← LieHom.map_lie, LieIdeal.mkQ_eq_zero]
    exact hNA (hbracket x y)
  let σ : L →ₗ⁅K⁆ Module.End K ((L ⧸ A) × K) := (adoAbelianShear (K := K)).comp A.mkQ
  obtain ⟨m', ρ, hker, hnil⟩ := ado_transport_fin (adoDirectSum ρL σ)
  refine ⟨m', ρ, fun x hx => ?_, fun x hx => hnil x ?_, fun had => hnil h ?_⟩
  · obtain ⟨hx₁, hx₂⟩ := (adoDirectSum_eq_zero_iff ρL σ x).mp (hker x hx)
    exact hρL x (A.mkQ_eq_zero.mp
      (adoAbelianShear_injective (hx₂.trans (map_zero adoAbelianShear).symm))) hx₁
  · exact adoDirectSum_isNilpotent ρL σ (hnilA x (hNA hx) hx) (adoAbelianShear_isNilpotent _)
  · exact adoDirectSum_isNilpotent ρL σ (hnilH h (Submodule.mem_span_singleton_self h) had)
      (adoAbelianShear_isNilpotent _)

/-- Every finite-dimensional nilpotent Lie algebra over a field `K` has a representation on some
`K^n` with zero kernel in which every element acts nilpotently. -/
private theorem adoNilpotent_representation
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [LieRing.IsNilpotent L] :
    ∃ (n : ℕ) (ρ : L →ₗ⁅K⁆ Module.End K (Fin n → K)),
      (∀ x, ρ x = 0 → x = 0) ∧ ∀ x, IsNilpotent (ρ x) := by
  rcases subsingleton_or_nontrivial L with _ | _
  · exact ⟨0, 0, fun x _ => Subsingleton.elim x 0, fun _ => IsNilpotent.zero⟩
  obtain ⟨A, hA, hder, h, hh⟩ := adoIdeal_exists_coatom (LieAlgebra.derivedSeries K L 1) le_rfl
    (LieAlgebra.derivedSeries_lt_top_of_solvable K L).ne
  have hfin : Module.finrank K A < Module.finrank K L := by
    rw [← finrank_top K L]
    exact Submodule.finrank_lt_finrank_of_lt hA.lt_top
  let _ : LieRing.IsNilpotent A :=
    Function.Injective.lieAlgebra_isNilpotent (f := A.incl) Subtype.val_injective
  obtain ⟨n, ρ₀, hρ₀, hnil₀⟩ := adoNilpotent_representation (K := K) (L := A)
  obtain ⟨m, ρ, hρ, hnilA, hnilh⟩ :=
    adoCoatom_representation A A hA le_rfl hder hh ρ₀ hρ₀ (fun a _ => hnil₀ a)
  let _ : LieRingModule L (Fin m → K) := LieRingModule.compLieHom (Fin m → K) ρ
  let _ : LieModule K L (Fin m → K) := LieModule.compLieHom (Fin m → K) ρ
  have hAnil : LieModule.IsNilpotent A (Fin m → K) := by
    rw [LieModule.isNilpotent_iff_forall' (R := K)]
    exact fun a => hnilA a.1 a.2
  have had : IsNilpotent (LieModule.toEnd K L L h) :=
    (LieModule.isNilpotent_iff_forall' (R := K)).mp
      (inferInstanceAs (LieRing.IsNilpotent L)) h
  exact ⟨m, ρ, hρ, (LieModule.isNilpotent_iff_forall' (R := K)).mp
    (adoNilpotent_of_codim_one_extension A h (adoCoatom_decomp A hA h hh) hAnil (hnilh had))⟩
termination_by Module.finrank K L
decreasing_by exact hfin

/-- Let `N` be an ideal of a finite-dimensional Lie algebra `L` over a field `K` that is nilpotent
as a Lie algebra and contains the first derived ideal of `L`. Then `L` has a representation on
some `K^n` with zero kernel in which every element of `N` acts nilpotently. -/
private theorem adoSolvable_representation
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L]
    (N : LieIdeal K L) [LieRing.IsNilpotent N]
    (hderived : (LieAlgebra.derivedSeries K L 1 : Submodule K L) ≤ N.toSubmodule) :
    ∃ (n : ℕ) (ρ : L →ₗ⁅K⁆ Module.End K (Fin n → K)),
      (∀ x, ρ x = 0 → x = 0) ∧ ∀ x ∈ N, IsNilpotent (ρ x) := by
  by_cases hN : N = ⊤
  · have hsurj : Function.Surjective N.incl := fun x => ⟨⟨x, hN ▸ LieSubmodule.mem_top x⟩, rfl⟩
    let _ : LieRing.IsNilpotent L := hsurj.lieAlgebra_isNilpotent
    obtain ⟨n, ρ, hρ, hnil⟩ := adoNilpotent_representation (K := K) (L := L)
    exact ⟨n, ρ, hρ, fun x _ => hnil x⟩
  obtain ⟨A, hA, hNA, h, hh⟩ := adoIdeal_exists_coatom N hderived hN
  have hfin : Module.finrank K A < Module.finrank K L := by
    rw [← finrank_top K L]
    exact Submodule.finrank_lt_finrank_of_lt hA.lt_top
  let _ : LieRing.IsNilpotent (N.comap A.incl) := adoComap_isNilpotent A N
  have hderivedA : (LieAlgebra.derivedSeries K A 1 : Submodule K A) ≤
      (N.comap A.incl).toSubmodule := fun x hx =>
    hderived (LieIdeal.derivedSeries_map_le (f := A.incl) 1 (LieIdeal.mem_map hx))
  obtain ⟨n, ρ₀, hρ₀, hnil₀⟩ := adoSolvable_representation (N.comap A.incl) hderivedA
  obtain ⟨m, ρ, hρ, hnil, -⟩ := adoCoatom_representation A N hA hNA hderived hh ρ₀ hρ₀ hnil₀
  exact ⟨m, ρ, hρ, hnil⟩
termination_by Module.finrank K L
decreasing_by exact hfin

-- Ado's theorem in characteristic zero, through the Levi decomposition.
private theorem ado_of_charZero
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] :
    ∃ (n : ℕ) (ρ : L →ₗ⁅K⁆ Module.End K (Fin n → K)), ∀ x, ρ x = 0 → x = 0 := by
  let R : LieIdeal K L := LieAlgebra.radical K L
  let N : LieIdeal K L := adoCommutatorIdeal R + LieAlgebra.center K L
  let _ : LieRing.IsNilpotent N := adoCommutator_add_center_isNilpotent R
  let _ : LieRing.IsNilpotent (N.comap R.incl) := adoComap_isNilpotent R N
  have hderivedR : (LieAlgebra.derivedSeries K R 1 : Submodule K R) ≤
      (N.comap R.incl).toSubmodule := by
    intro x hx
    change x.1 ∈ N
    have hxmap : R.incl x ∈ (LieAlgebra.derivedSeries K R 1).map R.incl :=
      LieIdeal.mem_map hx
    rw [R.derivedSeries_eq_derivedSeriesOfIdeal_map,
      LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero] at hxmap
    exact Submodule.mem_sup_left (LieSubmodule.mono_lie le_top le_rfl hxmap)
  obtain ⟨m, ρ₀, hρ₀, hnil₀⟩ := adoSolvable_representation (N.comap R.incl) hderivedR
  obtain ⟨C, -, hsum, hinter⟩ :=
    MathlibExt.Algebra.Lie.LandmarkWanted.levi_decomposition (K := K) (L := L)
  have hc : IsCompl R.toSubmodule C.toSubmodule := by
    constructor
    · rw [disjoint_iff]
      exact hinter
    · rw [codisjoint_iff]
      change (LieAlgebra.radical K L).toSubmodule ⊔ C.toSubmodule = ⊤
      simpa only [Submodule.add_eq_sup,
        LieIdeal.toLieSubalgebra_toSubmodule] using hsum
  obtain ⟨n, ρ, hρ, -⟩ := adoComplement_representation R N C hc (fun x _ a ha =>
    Submodule.mem_sup_left (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) ha)) ρ₀ hρ₀ hnil₀
  obtain ⟨n', ρ', hρ', -⟩ := ado_transport_fin (adoDirectSum ρ (LieModule.toEnd K L L))
  exact ⟨n', ρ', fun x hx => ado_faithful_of_faithful_on_center ρ
    (fun y hy => hρ y (LieAlgebra.center_le_radical K L hy)) x (hρ' x hx)⟩

/-! ### Positive characteristic

In positive characteristic, linear dependence of the Frobenius powers of each basis adjoint
gives a central relation in the enveloping algebra. In an ordered PBW word, insert each relation
in its own letter's block. This reduces long words in the quotient while preserving all degree-one
coordinates, so the left regular action of the Lie algebra on this finite quotient is faithful.
-/

noncomputable section

universe u v

variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]

open UniversalEnvelopingAlgebra.PBW

local notation "U" => UniversalEnvelopingAlgebra K L

-- A sequence in finite dimension has a term in the span of strictly earlier terms.
private theorem earlierRelation {M : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M]
    (f : ℕ → M) : ∃ (m : ℕ) (s : Finset ℕ) (c : ℕ → K),
      (∀ j ∈ s, j < m) ∧ f m = ∑ j ∈ s, c j • f j := by
  classical
  have hn : ¬ LinearIndependent K f := by
    intro h
    let n := Module.finrank K M + 1
    have h' := (h.comp (fun i : Fin n => i.val) Fin.val_injective).fintype_card_le_finrank
    simp [n] at h'
  rw [linearIndependent_iff'] at hn
  push Not at hn
  obtain ⟨s, c, hs, i, hi, hci⟩ := hn
  let t := s.filter (fun j => c j ≠ 0)
  have hit : i ∈ t := Finset.mem_filter.mpr ⟨hi, hci⟩
  let m := t.max' ⟨i, hit⟩
  have hm : m ∈ t := Finset.max'_mem _ _
  have hc : c m ≠ 0 := (Finset.mem_filter.mp hm).2
  have ht : ∑ j ∈ t, c j • f j = 0 := by
    rw [← hs]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hnj
    have : c j = 0 := by simpa [t, hj] using hnj
    simp [this]
  have hsum := t.sum_erase_add (fun j => c j • f j) hm
  rw [ht] at hsum
  refine ⟨m, t.erase m, fun j => -(c m)⁻¹ * c j, ?_, ?_⟩
  · intro j hj
    obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
    exact lt_of_le_of_ne (Finset.le_max' _ _ hj) hne
  · have hcm : c m • f m = -(∑ j ∈ t.erase m, c j • f j) := by
      calc
        c m • f m = (∑ j ∈ t.erase m, c j • f j) + c m • f m - (∑ j ∈ t.erase m, c j • f j) := by
          abel
        _ = _ := by rw [hsum, zero_sub]
    calc
      f m = (c m)⁻¹ • (c m • f m) := by simp [smul_smul, hc]
      _ = ∑ j ∈ t.erase m, (-(c m)⁻¹ * c j) • f j := by
        rw [hcm]
        simp [Finset.smul_sum, smul_smul, Finset.sum_neg_distrib]

-- In characteristic p the commutator with a p-power is an iterated commutator.
private theorem frobeniusCommutator {A : Type*} [Ring A] [Algebra K A]
    (p : ℕ) [Fact p.Prime] [CharP K p] (a : A) (r : ℕ) (x : A) :
    ((LieAlgebra.ad K A a) ^ (p ^ r)) x = a ^ (p ^ r) * x - x * a ^ (p ^ r) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP (Module.End K A) p :=
    charP_of_injective_algebraMap (algebraMap K (Module.End K A)).injective p
  rw [LieAlgebra.ad_eq_lmul_left_sub_lmul_right, Pi.sub_apply,
    sub_pow_expChar_pow_of_commute p r (LinearMap.commute_mulLeft_right a a),
    LinearMap.pow_mulLeft, LinearMap.pow_mulRight, LinearMap.sub_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]

private theorem adGenerator (x y : L) (n : ℕ) :
    (LieAlgebra.ad K U (ι K x) ^ n) (ι K y) = ι K ((LieAlgebra.ad K L x ^ n) y) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
    change (LieAlgebra.ad K U (ι K x) ^ n) ⁅ι K x, ι K y⁆ = _
    rw [← LieHom.map_lie, ih]
    rfl

private def relationValue {A : Type*} [Ring A] [Algebra K A] (a : A) (e : ℕ → ℕ)
    (m : ℕ) (s : Finset ℕ) (c : ℕ → K) : A :=
  a ^ e m - ∑ j ∈ s, c j • a ^ e j

private theorem centralRelation [FiniteDimensional K L] (p : ℕ) [Fact p.Prime] [CharP K p]
    (x : L) : ∃ (m : ℕ) (s : Finset ℕ) (c : ℕ → K), (∀ j ∈ s, j < m) ∧
      ∀ u : U, Commute (relationValue (ι K x) (fun j => p ^ (j + 1)) m s c) u := by
  let e := fun j : ℕ => p ^ (j + 1)
  let δ := LieAlgebra.ad K L x
  obtain ⟨m, s, c, hlt, h⟩ := earlierRelation (K := K) (fun j => δ ^ e j)
  let a := ι K x
  let z := relationValue a e m s c
  have hf (j : ℕ) (y : L) : a ^ e j * ι K y - ι K y * a ^ e j = ι K ((δ ^ e j) y) :=
    (frobeniusCommutator (K := K) p a (j + 1) (ι K y)).symm.trans (adGenerator x y (e j))
  have hz (y : L) : Commute z (ι K y) := by
    change (a ^ e m - ∑ j ∈ s, c j • a ^ e j) * ι K y =
      ι K y * (a ^ e m - ∑ j ∈ s, c j • a ^ e j)
    have hy := congrArg (fun t : Module.End K L => ι K (t y)) h
    have hsum : a ^ e m * ι K y - ι K y * a ^ e m =
        ∑ j ∈ s, c j • (a ^ e j * ι K y - ι K y * a ^ e j) := by
      simpa only [hf, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul] using hy
    simp only [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    simp only [smul_sub, Finset.sum_sub_distrib] at hsum
    linear_combination (norm := abel) hsum
  refine ⟨m, s, c, hlt, ?_⟩
  intro u
  induction u using UniversalEnvelopingAlgebra.induction K L with
  | algebraMap r => exact (Algebra.commutes r z).symm
  | ι y => exact hz y
  | mul _ _ ha hb => exact ha.mul_right hb
  | add _ _ ha hb => exact ha.add_right hb

-- Split an ordered word into the letters below i, the entire block of i's, and those above i.
private theorem splitBlock {I : Type*} [LinearOrder I] (i : I) (w : List I)
    (hw : w.Pairwise (· ≤ ·)) : ∃ l r : List I,
      w = l ++ List.replicate (w.count i) i ++ r ∧ (∀ a ∈ l, a < i) ∧ ∀ a ∈ r, i < a := by
  induction w with
  | nil => exact ⟨[], [], by simp⟩
  | cons a w ih =>
    obtain ⟨ha, hw'⟩ := List.pairwise_cons.mp hw
    rcases lt_trichotomy a i with h | rfl | h
    · obtain ⟨l, r, he, hl, hr⟩ := ih hw'
      refine ⟨a :: l, r, ?_, ?_, hr⟩
      · simpa [List.count_cons, h.ne, Ne.symm h.ne] using congrArg (List.cons a) he
      · simpa using And.intro h hl
    · obtain ⟨l, r, he, hl, hr⟩ := ih hw'
      have hempty : l = [] := by
        cases l with
        | nil => rfl
        | cons v vs =>
          exact False.elim ((not_lt_of_ge (ha v (by rw [he]; simp))) (hl v (by simp)))
      subst l
      simp only [List.nil_append] at he
      refine ⟨[], r, ?_, by simp, hr⟩
      simpa [List.count_cons, List.replicate_succ] using congrArg (List.cons a) he
    · have hn : i ∉ a :: w := by
        intro hi
        rcases List.mem_cons.mp hi with h' | h'
        · exact h.ne h'
        · exact (not_le_of_gt h) (ha i h')
      refine ⟨[], a :: w, ?_, by simp, ?_⟩
      · simp [List.count_eq_zero.mpr hn]
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h
        · exact lt_of_lt_of_le h (ha v hv)

/-- If the ordered word `l ++ i^m ++ r` has only letters below `i` in `l` and only letters above
`i` in `r`, then replacing the block `i^m` by any block `i^n` gives an ordered word. -/
private theorem orderedBlock {I : Type*} [LinearOrder I] {l r : List I} {i : I} {m : ℕ}
    (hw : (l ++ List.replicate m i ++ r).Pairwise (· ≤ ·))
    (h₁ : ∀ a ∈ l, a < i) (h₂ : ∀ a ∈ r, i < a) (n : ℕ) :
    (l ++ List.replicate n i ++ r).Pairwise (· ≤ ·) := by
  simp only [List.pairwise_append, List.mem_append, List.mem_replicate] at hw ⊢
  grind

private theorem wordPower {d : ℕ} (b : Module.Basis (Fin d) K L) (i : Fin d) (n : ℕ) :
    basisWord b (List.replicate n i) = ι K (b i) ^ n := by
  simp [basisWord, word]

private theorem degreeOne_long {d : ℕ} (b : Module.Basis (Fin d) K L) (w : List (Fin d))
    (hw : w.Pairwise (· ≤ ·)) (hn : 2 ≤ w.length) : degreeOneProjection b (basisWord b w) = 0 := by
  let v : OrderedWord (Fin d) := ⟨w, hw⟩
  unfold degreeOneProjection
  rw [LinearMap.comp_apply, pbwCoordinates_basisWord, normalize_ordered b v,
    Finsupp.linearCombination_single, one_smul]
  have hlen : 2 ≤ v.val.length := hn
  generalize v.val = ws at hlen ⊢
  cases ws with
  | nil => rfl
  | cons i ws =>
    cases ws with
    | nil => simp at hlen
    | cons j ws => rfl

-- Slide the central relation between two parts of a word; no commutations of letters are needed.
private theorem slide {d : ℕ} (b : Module.Basis (Fin d) K L) (i : Fin d) (e : ℕ → ℕ)
    (m : ℕ) (s : Finset ℕ) (c : ℕ → K)
    (hz : ∀ u : U, Commute (relationValue (ι K (b i)) e m s c) u)
    (l r : List (Fin d)) :
    basisWord b (l ++ r) * relationValue (ι K (b i)) e m s c =
      basisWord b (l ++ List.replicate (e m) i ++ r) -
        ∑ j ∈ s, c j • basisWord b (l ++ List.replicate (e j) i ++ r) := by
  rw [basisWord_append, mul_assoc, ← (hz _).eq, ← mul_assoc]
  simp only [relationValue, basisWord_append, wordPower, mul_sub, sub_mul, Finset.mul_sum,
    Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

private theorem spanAllWords {d : ℕ} (b : Module.Basis (Fin d) K L) (T : Submodule K U)
    (h : ∀ v : OrderedWord (Fin d), basisWord b v.val ∈ T) (u : U) : u ∈ T := by
  have hle : Submodule.span K (Set.range (orderedWordValue b)) ≤ T :=
    Submodule.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact h v)
  rw [orderedWord_spanning] at hle
  exact hle Submodule.mem_top

private theorem annihilateRelation {d : ℕ} (b : Module.Basis (Fin d) K L) (i : Fin d)
    (e : ℕ → ℕ) (m : ℕ) (s : Finset ℕ) (he : ∀ j ∈ insert m s, 2 ≤ e j) (c : ℕ → K)
    (hz : ∀ u : U, Commute (relationValue (ι K (b i)) e m s c) u) (u : U) :
    degreeOneProjection b (u * relationValue (ι K (b i)) e m s c) = 0 := by
  let z := relationValue (ι K (b i)) e m s c
  refine spanAllWords b (LinearMap.ker ((degreeOneProjection b).comp (LinearMap.mulRight K z))) ?_ u
  intro ⟨w, hw⟩
  obtain ⟨l, r, heq, h₁, h₂⟩ := splitBlock i w hw
  have ho := hw
  rw [heq] at ho
  have hword (j : ℕ) (hj : j ∈ insert m s) : degreeOneProjection b
      (basisWord b ((l ++ List.replicate (w.count i) i) ++ List.replicate (e j) i ++ r)) = 0 := by
    rw [List.append_assoc l, ← List.replicate_add]
    exact degreeOne_long b _ (orderedBlock ho h₁ h₂ _) (by simp; have := he j hj; omega)
  change degreeOneProjection b (basisWord b w * relationValue _ _ _ _ _) = 0
  rw [heq, slide b i e m s c hz, map_sub, map_sum, hword m (Finset.mem_insert_self m s),
    Finset.sum_eq_zero (fun j hj => by
      rw [map_smul, hword j (Finset.mem_insert_of_mem hj), smul_zero]), sub_zero]

private def multiples {d : ℕ} (z : Fin d → U) : Submodule K U :=
  (Ideal.span (Set.range z) : Submodule U U).restrictScalars K

private def quotientAction {d : ℕ} (z : Fin d → U) : L →ₗ⁅K⁆ Module.End K (U ⧸ multiples z) :=
  adoQuotientRepresentation adoLeftRegularLie (multiples z)
    fun _ _ hv => Ideal.mul_mem_left _ _ hv

-- Degree reduction terminates because the relation for each generator has strictly lower powers.
private theorem finiteQuotient {d : ℕ} (b : Module.Basis (Fin d) K L) (e : ℕ → ℕ)
    (m : Fin d → ℕ) (s : Fin d → Finset ℕ) (c : Fin d → ℕ → K)
    (hlt : ∀ i j, j ∈ s i → e j < e (m i))
    (hz : ∀ i (u : U), Commute (relationValue (ι K (b i)) e (m i) (s i) (c i)) u) :
    Module.Finite K (U ⧸ multiples (fun i => relationValue (ι K (b i)) e (m i) (s i) (c i))) := by
  classical
  let z := fun i => relationValue (ι K (b i)) e (m i) (s i) (c i)
  let Q := multiples z
  let B := (∑ i, e (m i)) + 1
  let short := (fun w => Q.mkQ (basisWord b w)) '' {w : List (Fin d) | w.length < B}
  let T := Submodule.span K short
  let _ : Module.Finite K T := Module.Finite.span_of_finite K ((List.finite_length_lt _ B).image _)
  have hall (w : List (Fin d)) (hw : w.Pairwise (· ≤ ·)) : Q.mkQ (basisWord b w) ∈ T := by
    induction hlen : w.length using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      by_cases hshort : w.length < B
      · exact Submodule.subset_span ⟨w, hshort, rfl⟩
      obtain ⟨i, hi⟩ := adoExists_le_count (fun i => e (m i)) w (by omega)
      obtain ⟨l, r, heq, h₁, h₂⟩ := splitBlock i w hw
      have ho := hw
      rw [heq] at ho
      let k := w.count i - e (m i)
      let pre := l ++ List.replicate k i
      have hew : pre ++ List.replicate (e (m i)) i ++ r = w := by
        dsimp only [pre]
        rw [List.append_assoc l (List.replicate k i) (List.replicate (e (m i)) i),
          ← List.replicate_add, show k + e (m i) = w.count i from Nat.sub_add_cancel hi]
        exact heq.symm
      have hklen := congrArg List.length hew
      simp only [List.length_append, List.length_replicate] at hklen
      have hlow (j : ℕ) (hj : j ∈ s i) :
          Q.mkQ (basisWord b (pre ++ List.replicate (e j) i ++ r)) ∈ T := by
        apply ih _ _ _ _ rfl
        · simp only [List.length_append, List.length_replicate]
          have := hlt i j hj
          omega
        · dsimp [pre]
          rw [List.append_assoc l, ← List.replicate_add]
          exact orderedBlock ho h₁ h₂ _
      have hrel := slide b i e (m i) (s i) (c i) (hz i) pre r
      rw [hew] at hrel
      have hq : Q.mkQ (basisWord b (pre ++ r) * z i) = 0 :=
        (Submodule.Quotient.mk_eq_zero Q).mpr
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
      change Q.mkQ (basisWord b (pre ++ r) * relationValue _ _ _ _ _) = 0 at hq
      rw [hrel, map_sub, map_sum, sub_eq_zero] at hq
      rw [hq]
      exact T.sum_mem fun j hj => by rw [map_smul]; exact T.smul_mem _ (hlow j hj)
  apply Module.Finite.of_surjective T.subtype
  intro v
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective Q v
  exact ⟨⟨_, spanAllWords b (T.comap Q.mkQ) (fun w => hall w.val w.property) u⟩, rfl⟩

private theorem positiveCharacteristic [FiniteDimensional K L]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ (n : ℕ) (ρ : L →ₗ⁅K⁆ Module.End K (Fin n → K)), ∀ x, ρ x = 0 → x = 0 := by
  classical
  let b := Module.finBasis K L
  let e := fun j : ℕ => p ^ (j + 1)
  choose m s c hlt hz using fun i => centralRelation (K := K) p (b i)
  let z := fun i => relationValue (ι K (b i)) e (m i) (s i) (c i)
  have hp : Nat.Prime p := Fact.out
  have he (j : ℕ) : 2 ≤ e j := by
    calc
      2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (j + 1) := Nat.pow_le_pow_right hp.pos (by omega)
  let Q := multiples z
  let _ : Module.Finite K (U ⧸ Q) := finiteQuotient b e m s c
    (fun i j hj => Nat.pow_lt_pow_right hp.one_lt (by have := hlt i j hj; omega)) hz
  obtain ⟨n, ρ, hρ, -⟩ := ado_transport_fin (quotientAction z)
  refine ⟨n, ρ, fun x hx => ?_⟩
  have hmem := (Submodule.Quotient.mk_eq_zero Q).mp (LinearMap.congr_fun (hρ x hx) (Q.mkQ 1))
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun U).mp hmem
  have hzero : degreeOneProjection b (ι K x * 1) = 0 := by
    refine (congrArg (degreeOneProjection b) hu).symm.trans ?_
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => annihilateRelation b i e _ _ (fun j _ => he j) _ (hz i) _
  rw [mul_one] at hzero
  exact (LinearMap.congr_fun (degreeOneProjection_comp_ι b) x).symm.trans hzero

end

/--
**Ado's theorem.** Every finite-dimensional Lie algebra $L$ over a field $K$ has a faithful
finite-dimensional representation: there are a natural number $n$ and an injective homomorphism of
Lie algebras over $K$ from $L$ into the Lie algebra of $K$-linear endomorphisms of $K^n$ with the
commutator bracket. Ado's classical theorem is the special case where $K$ has characteristic zero;
the case of positive characteristic is due to Iwasawa.

Proves `Wanted` entry `ado`.

Proof: In characteristic zero, following Tao's 2011 route, the nilpotent and solvable cases are
proved by induction using finite-dimensional quotients of universal enveloping algebras. The
general case uses the Levi decomposition and combines the resulting radical representation with
the adjoint representation. In positive characteristic, the left regular action on a quotient of
the universal enveloping algebra by central Frobenius relations is faithful and finite-dimensional.

Source: I. D. Ado, Bull. Soc. Phys.-Math. Kazan 7 (1935) and 1947 char-zero theorem; Bourbaki, Lie
Groups and Lie Algebras; K. Iwasawa, On the representation of Lie algebras, Japanese Journal of
Mathematics 19 (1948), 405–426, for arbitrary fields.
-/
public theorem ado
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] :
    ∃ (n : ℕ) (ρ : L →ₗ⁅K⁆ Module.End K (Fin n → K)),
      Function.Injective ρ := by
  obtain ⟨n, ρ, hρ⟩ : ∃ (n : ℕ) (ρ : L →ₗ⁅K⁆ Module.End K (Fin n → K)), ∀ x, ρ x = 0 → x = 0 := by
    rcases CharP.exists' K with h | ⟨p, hp, h⟩
    · exact ado_of_charZero
    · exact positiveCharacteristic p
  exact ⟨n, ρ, (injective_iff_map_eq_zero ρ).mpr hρ⟩

end MathlibExt.Algebra.Lie.LandmarkWanted
