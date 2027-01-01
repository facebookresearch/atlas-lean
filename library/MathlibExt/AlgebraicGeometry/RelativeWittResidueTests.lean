/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Reduction of ramified Witt coefficients

Let $B$ be a complete DVR finite and totally ramified over $W(k)$, with perfect residue field
$k$ of characteristic $p$. For each perfect $k$-algebra $R$, the zeroth Witt coefficient and
the residue map of $B$ give a natural reduction $W(R) \otimes_{W(k)} B \to R$. This map
reflects units: the uniformizer lies in every maximal ideal of the tensor ring, and the zeroth
Witt coefficient reflects units. This coefficient calculation does not require the point
realization, scalar extension, matrix action, or orbit coordinates supplied to the quotient theorem.
-/

public noncomputable section

open MathlibExt.AlgebraicGeometry.RelativeWittLoopTests
open MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
open scoped TensorProduct
namespace MathlibExt.AlgebraicGeometry.RelativeWittResidueTests
attribute [local instance] wittAlgebra
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] {B : Type} [CommRing B] [IsDomain B]
  [Algebra (WittVector p k) B] {pi : B} (C : CoefficientData p k B pi) (R : PerfectAlgebra p k)
private abbrev resB : B →+* k := by
  have dvr := C.discrete
  exact C.residue.toRingHom.comp (IsLocalRing.residue B)

/-- **Reduction to the residue test algebra.** For ramified coefficient data $B$ with residue
field $k$ and a perfect $k$-algebra $R$, the ring map $W(R)\otimes_{W(k)}B\to R$ sends
$w\otimes b$ to $w_0\bar b$, where $w_0$ is the zeroth Witt coordinate and $\bar b$ is the
residue of $b$ mapped into $R$. The tensor ring is Zhu's; this map is constructed here.

Source: [X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*
(§0.5, pp. 6–7)][zhu2014affine]. -/
def reduction : Integral p k B R →+* R.obj := by
  let alg : Algebra (WittVector p k) R.obj :=
    ((algebraMap k R.obj).comp WittVector.constantCoeff).toAlgebra
  let f : WittVector p R.obj →ₐ[WittVector p k] R.obj :=
    { __ := WittVector.constantCoeff, commutes' := fun _ ↦ rfl }
  let g : B →ₐ[WittVector p k] R.obj :=
    { __ := (algebraMap k R.obj).comp (resB C), commutes' := fun w ↦
        congrArg (algebraMap k R.obj) (RingHom.congr_fun C.residue_normalized w) }
  exact (Algebra.TensorProduct.lift f g fun _ _ ↦ .all _ _).toRingHom

private theorem reduction_tmul (w : WittVector p R.obj) (b : B) :
    reduction C R (w ⊗ₜ[WittVector p k] b) = w.coeff 0 * algebraMap k R.obj (resB C b) := rfl

include C

private theorem uniformizer_mem (m : Ideal (Integral p k B R)) [hm : m.IsMaximal] :
    coefficient p k B R pi ∈ m := by
  have fin := C.finite
  have hmax := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := WittVector p R.obj) m
  have hpW : (p : WittVector p R.obj) ∈ Ring.jacobson (WittVector p R.obj) := by
    rcases subsingleton_or_nontrivial R.obj with h | h
    · have hz : (p : WittVector p R.obj) = 0 := by ext; exact Subsingleton.elim _ _
      rw [hz]; exact Ideal.zero_mem _
    · have charR : CharP R.obj p := (CharP.charP_iff_prime_eq_zero hp.out).mpr R.property.1
      have perfR : PerfectRing R.obj p := ⟨R.property.2⟩
      exact IsAdicComplete.le_jacobson _ (Ideal.subset_span (Set.mem_singleton _))
  have hpT : (p : Integral p k B R) ∈ m := by
    simpa only [Ideal.mem_under, map_natCast] using
      Ring.jacobson_le_of_isMaximal (m.under (WittVector p R.obj)) hpW
  have hdvd : (p : B) ∣ pi ^ C.ramification := by
    apply Ideal.mem_span_singleton.mp
    rw [C.ramification_ideal, Ideal.span_singleton_pow]
    exact Ideal.subset_span (Set.mem_singleton _)
  apply hm.isPrime.mem_of_pow_mem C.ramification
  rw [← map_pow]
  apply m.mem_of_dvd (map_dvd (coefficient p k B R) hdvd)
  simpa only [map_natCast] using hpT

private theorem lift_coeff (b : B) : ∃ u : WittVector p k,
    pi ∣ b - algebraMap _ B u := by
  have dvr := C.discrete
  obtain ⟨u, hu⟩ := WittVector.constantCoeff_surjective p (resB C b)
  refine ⟨u, Ideal.mem_span_singleton.mp ?_⟩
  rw [← C.maximal, ← IsLocalRing.residue_eq_zero_iff]
  apply C.residue.injective
  change (resB C) (b - algebraMap _ B u) = _
  rw [map_sub, ← RingHom.comp_apply, C.residue_normalized, hu, sub_self, map_zero]

private theorem left_surj_image {S : Type} [CommRing S] (q : Integral p k B R →+* S)
    (hq : q (coefficient p k B R pi) = 0) (x : Integral p k B R) :
    ∃ w : WittVector p R.obj, (q.comp (algebraMap _ _)) w = q x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨w, hw⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨w + v, by rw [map_add, hw, hv, map_add]⟩
  | tmul w b =>
    obtain ⟨u, hu⟩ := lift_coeff C b
    let f := q.comp (coefficient p k B R)
    have h : f b = f (algebraMap _ B u) := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact zero_dvd_iff.mp (hq ▸ map_dvd f hu)
    refine ⟨w * (wittScalars p k R u), ?_⟩
    change q ((w * wittScalars p k R u) ⊗ₜ[WittVector p k] 1) = q (w ⊗ₜ b)
    have split (t : B) : q (w ⊗ₜ[WittVector p k] t) = q (w ⊗ₜ 1) * f t := by
      change _ = q (w ⊗ₜ 1) * q (1 ⊗ₜ t)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [split b, h, ← split, mul_comm w]
    change q ((u • w) ⊗ₜ 1) = _
    rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

private theorem reduction_left (w : WittVector p R.obj) :
    reduction C R (algebraMap _ _ w) = w.coeff 0 := by
  change reduction C R (w ⊗ₜ 1) = _
  rw [reduction_tmul, map_one, map_one, mul_one]

private theorem reduction_pi : reduction C R (coefficient p k B R pi) = 0 := by
  have dvr := C.discrete
  have hz : (IsLocalRing.residue B) pi = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, C.maximal]
    exact Ideal.subset_span (Set.mem_singleton _)
  change reduction C R (1 ⊗ₜ pi) = 0
  simp only [reduction_tmul, resB, RingHom.comp_apply, hz, map_zero, mul_zero]

/-- **Reduction reflects units.** For a perfect test algebra $R$, an element of
$W(R)\otimes_{W(k)}B$ is a unit whenever its image in $R$ is a unit. For Zhu's ramified
coefficient ring this is proved here by testing maximal ideals and using the zeroth Witt
coordinate to detect units in $W(R)$.

Source: [X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*
(§0.5, pp. 6–7)][zhu2014affine]. -/
theorem reduction_isLocalHom : IsLocalHom (reduction C R) := by
  constructor
  intro x hx
  by_contra h
  obtain ⟨m, hm, hxm⟩ := exists_max_ideal_of_mem_nonunits h
  let q := Ideal.Quotient.mk m
  have hz : q (coefficient p k B R pi) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (uniformizer_mem C R m)
  obtain ⟨w, hw⟩ := left_surj_image C R (q.prod (reduction C R)) (Prod.ext hz (reduction_pi C R)) x
  have hw₀ : IsUnit (w.coeff 0) := by
    have he : reduction C R (algebraMap _ _ w) = reduction C R x := congrArg Prod.snd hw
    rw [← reduction_left C R, he]
    exact hx
  have hwU : IsUnit w := by
    rcases subsingleton_or_nontrivial R.obj with hs | hn
    · have hw1 : w = 1 := by ext; exact Subsingleton.elim _ _
      rw [hw1]; exact isUnit_one
    · have charR : CharP R.obj p := (CharP.charP_iff_prime_eq_zero hp.out).mpr R.property.1
      exact (WittVector.mkUnit hw₀.unit_spec.symm).isUnit
  have he : q (algebraMap _ _ w) = q x := congrArg Prod.fst hw
  have hmW : algebraMap _ _ w ∈ m := Ideal.Quotient.eq_zero_iff_mem.mp
    (he.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hxm))
  exact hm.isPrime.ne_top (m.eq_top_of_isUnit_mem hmW (hwU.map _))

variable {R} in
/-- **Naturality of reduction.** For a morphism $f:R\to S$ of perfect test algebras, extending
coefficients by $W(f)\otimes 1_B$ and then reducing to $S$ agrees with reducing to $R$ and
then applying $f$. This compatibility for Zhu's tensor rings is proved here on pure tensors
and extended by additivity.

Source: [X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*
(§0.5, pp. 6–7)][zhu2014affine]. -/
theorem reduction_natural {S : PerfectAlgebra p k} (f : R ⟶ S) (x : Integral p k B R) :
    reduction C S (integralMap p k B f x) = f.hom.hom (reduction C R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul w b =>
    change reduction C S (WittVector.map f.hom.hom.toRingHom w ⊗ₜ b) = _
    rw [reduction_tmul, reduction_tmul, map_mul, AlgHom.commutes]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end MathlibExt.AlgebraicGeometry.RelativeWittResidueTests
