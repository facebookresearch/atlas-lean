/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Smooth.Local
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.LocalRing.Quotient
import MathlibExt.Algebra.PointDerivations
import Mathlib.Tactic.LinearCombination

/-!
# A conormal test using finite local algebras

For a local presentation with rational residue field, Artin–Rees gives a
truncation in which the conormal space is still visible. The difference
between the projection and a lift through the presented algebra is then a
point derivation detecting every nonzero conormal class. Apply the Jacobian
criterion to deduce formal smoothness.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

open Algebra PointDerivations IsLocalRing KaehlerDifferential TensorProduct

universe u

variable {k P S : Type u} [Field k] [CommRing P] [Algebra k P] [CommRing S] [Algebra k S]

/-- Lifting maps of a commutative algebra over a field across nilpotent
surjections between finite local algebras in the same universe. -/
def LiftsArtin (k A : Type u) [Field k] [CommRing A] [Algebra k A] : Prop :=
  ∀ ⦃R B : Type u⦄ [CommRing R] [Algebra k R] [CommRing B] [Algebra k B]
    [Module.Finite k R] [IsLocalRing R] [Module.Finite k B] [IsLocalRing B]
    (q : R →ₐ[k] B), Function.Surjective q → (∀ z, q z = 0 → IsNilpotent z) →
    ∀ a : A →ₐ[k] B, ∃ b : A →ₐ[k] R, q.comp b = a

/-- Evaluate a point derivation on the cotangent space using
`Derivation.liftKaehlerDifferential` and `LinearMap.liftBaseChange`. -/
private lemma vanishes_of_tensor {V : Type u} [AddCommGroup V] [Module k V]
    (e : P →ₐ[k] k) (d : P →ₗ[k] V) (hd : d ∈ PointDerivations k P e V) (x : P)
    (h : letI := e.toRingHom.toAlgebra
         (1 : k) ⊗ₜ[P] D k P x = 0) : d x = 0 := by
  let := e.toRingHom.toAlgebra
  let := Module.compHom V e.toRingHom
  have : IsScalarTower k P V := ⟨fun r z v ↦ by
    change e (r • z) • v = r • e z • v
    rw [map_smul, smul_assoc]⟩
  have : IsScalarTower P k V := ⟨fun z r v ↦ mul_smul (e z) r v⟩
  let δ : Derivation k P V := ⟨d, apply_one hd, hd⟩
  have he := congrArg (δ.liftKaehlerDifferential.liftBaseChange k) h
  rw [LinearMap.liftBaseChange_tmul, one_smul, map_zero] at he
  change δ.liftKaehlerDifferential.compDer (D k P) x = 0 at he
  rw [δ.liftKaehlerDifferential_comp] at he
  exact he

variable [IsLocalRing P] [IsNoetherianRing P]

local notation "m" => maximalIdeal P

/-- Truncate deeply enough to preserve the conormal space, by
`Ideal.exists_pow_inf_eq_pow_smul` (Artin–Rees). -/
private lemma truncation_depth (I : Ideal P) : ∃ n : ℕ, (m * I ⊔ m ^ (n + 1)) ⊓ I ≤ m * I := by
  obtain ⟨n, h⟩ := Ideal.exists_pow_inf_eq_pow_smul m I
  have he := h (n + 1) (Nat.le_succ _)
  simp only [Ideal.smul_eq_mul, Ideal.mul_top, Nat.add_sub_cancel_left, pow_one] at he
  refine ⟨n, ?_⟩
  rw [sup_inf_assoc_of_le _ Ideal.mul_le_right, he]
  exact sup_le le_rfl (Ideal.mul_mono_right inf_le_right)

/-- A proper quotient killing a power of the maximal ideal has finite
dimension over the base field when the residue field is rational, by
`IsSemiprimaryRing.finite_of_isArtinian`. -/
private lemma finite_truncation (e : P →ₐ[k] k) (J : Ideal P) [IsLocalRing (P ⧸ J)]
    (n : ℕ) (h : m ^ n ≤ J) : Module.Finite k (P ⧸ J) := by
  let u := Ideal.Quotient.mk J
  have hu := map_maximalIdeal_of_surjective u Ideal.Quotient.mk_surjective
  have : IsArtinianRing (P ⧸ J) := by
    rw [isArtinianRing_iff_isNilpotent_maximalIdeal, ← hu]
    refine ⟨n, ?_⟩
    rw [← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact h
  have : Module.Finite k ((P ⧸ J) ⧸ Ring.jacobson (P ⧸ J)) := by
    rw [ringJacobson_eq_maximalIdeal]
    refine Module.Finite.of_surjective (Algebra.ofId k _).toLinearMap ?_
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨e x, Eq.symm (Ideal.Quotient.eq.mpr ?_)⟩
    change u x - u (algebraMap k P (e x)) ∈ maximalIdeal (P ⧸ J)
    rw [← hu, ← map_sub]
    exact Ideal.mem_map_of_mem _
      (le_maximalIdeal (RingHom.ker_ne_top _) (sub_algebraMap_mem_ker e x))
  exact IsSemiprimaryRing.finite_of_isArtinian k (P ⧸ J) (P ⧸ J)

omit [IsNoetherianRing P] in
/-- Two maps agreeing modulo a kernel killed by the maximal ideal differ
by a point derivation. The product of two differences vanishes
by the square-zero hypothesis. -/
private lemma difference_is_derivation {R B : Type u} [CommRing R] [Algebra k R]
    [CommRing B] [Algebra k B] (e : P →ₐ[k] k) (u v : P →ₐ[k] R) (q : R →ₐ[k] B)
    (h : ∀ x, q (u x) = q (v x)) (ha : ∀ x ∈ m, ∀ z, q z = 0 → u x * z = 0)
    (hz : ∀ x y, q x = 0 → q y = 0 → x * y = 0) :
    u.toLinearMap - v.toLinearMap ∈ PointDerivations k P e R := by
  have he (x) : q (u x - v x) = 0 := by rw [map_sub, h, sub_self]
  have hs (x y) : e x • (u y - v y) = u x * (u y - v y) := by
    have hx := le_maximalIdeal (RingHom.ker_ne_top _) (sub_algebraMap_mem_ker e x)
    have H := ha _ hx _ (he y)
    rw [map_sub, u.commutes, sub_mul, sub_eq_zero] at H
    exact (Algebra.smul_def _ _).trans H.symm
  intro x y
  change u (x * y) - v (x * y) = e x • (u y - v y) + e y • (u x - v x)
  rw [map_mul, map_mul, hs, hs]
  linear_combination -hz _ _ (he x) (he y)

/-- Apply the lifting property once between two truncations and evaluate
the resulting point derivation on a relation. -/
private lemma conormal_of_lifting [Nontrivial S] (e : P →ₐ[k] k)
    (π : P →ₐ[k] S) (hπ : Function.Surjective π) (hl : LiftsArtin k S)
    (x : RingHom.ker π.toRingHom)
    (h : letI := e.toRingHom.toAlgebra
         (1 : k) ⊗ₜ[P] D k P x.val = 0) : x.val ∈ m * RingHom.ker π.toRingHom := by
  let I := RingHom.ker π.toRingHom
  have hI : I ≤ m := le_maximalIdeal (RingHom.ker_ne_top _)
  obtain ⟨n, hn⟩ := truncation_depth I
  let J := m * I ⊔ m ^ (n + 1)
  let K := I ⊔ m ^ (n + 1)
  have hjk : J ≤ K := sup_le_sup_right Ideal.mul_le_right _
  have hk : K ≤ m := sup_le hI (Ideal.pow_le_self (Nat.succ_ne_zero n))
  have ha : m * K ≤ J := by
    rw [show K = I ⊔ m ^ (n + 1) from rfl, Ideal.mul_sup]
    exact sup_le_sup le_rfl Ideal.mul_le_right
  have : Nontrivial (P ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (hjk.trans hk))
  have : Nontrivial (P ⧸ K) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' hk)
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective
  have := finite_truncation e J (n + 1) le_sup_right
  have := finite_truncation e K (n + 1) le_sup_right
  let u := Ideal.Quotient.mkₐ k J
  let q := Ideal.Quotient.factorₐ k hjk
  have hq : Function.Surjective q := Ideal.Quotient.factor_surjective hjk
  have he (z) : q (u z) = 0 ↔ z ∈ K := Ideal.Quotient.eq_zero_iff_mem
  have hz (z w) (h₁ : q z = 0) (h₂ : q w = 0) : z * w = 0 := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mkₐ_surjective k J z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mkₐ_surjective k J w
    change u z * u w = 0
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (ha (Ideal.mul_mem_mul (hk ((he z).mp h₁)) ((he w).mp h₂)))
  have hi : I ≤ RingHom.ker (q.comp u).toRingHom :=
    fun z hy ↦ (he z).mpr ((show I ≤ K from le_sup_left) hy)
  obtain ⟨b, hb⟩ := hl q hq (fun z h ↦ ⟨2, (sq z).trans (hz z z h h)⟩)
    (π.liftOfSurjective hπ (q.comp u) hi)
  have hv (z) : q (u z) = q ((b.comp π) z) := by
    change (q.comp u) z = (q.comp b) (π z)
    rw [hb, AlgHom.liftOfSurjective_apply]
  have hd := difference_is_derivation e u (b.comp π) q hv (by
    intro z h₁ w h₂
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mkₐ_surjective k J w
    change u z * u w = 0
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (ha (Ideal.mul_mem_mul h₁ ((he w).mp h₂)))) hz
  have hx := vanishes_of_tensor e _ hd x.val h
  change u x.val - b (π x.val) = 0 at hx
  rw [show π x.val = 0 from x.property, map_zero, sub_zero] at hx
  exact hn ⟨Ideal.Quotient.eq_zero_iff_mem.mp hx, x.property⟩

omit [IsNoetherianRing P] [Algebra k P] in
/-- Relations in the product with the maximal ideal give the zero
residue tensor by `Submodule.map_smul''` and `TensorProduct.smul_tmul`. -/
private lemma conormal_tensor_zero [Algebra P k] (he : m ≤ RingHom.ker (algebraMap P k))
    (I : Ideal P) (x : I) (hx : x.val ∈ m * I) : (1 : k) ⊗ₜ[P] x = 0 := by
  have hi : (m • (⊤ : Submodule P I)).map I.subtype = m * I := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, Ideal.smul_eq_mul]
  rw [← hi] at hx
  obtain ⟨y, hy, h⟩ := hx
  have : y = x := Subtype.ext h
  subst x
  refine Submodule.smul_induction_on hy ?_ ?_
  · intro r hr z _
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, show algebraMap P k r = 0 from he hr,
      zero_mul, zero_tmul]
  · intro x y h₁ h₂
    rw [tmul_add, h₁, h₂, add_zero]

/-- For a local algebra over a field with a rational point, lifting across
finite local nilpotent surjections implies formal smoothness if it admits a
surjection from a Noetherian local formally smooth algebra with finite free
differentials. Apply `FormallySmooth.iff_injective_cotangentComplexBaseChange`
to the conormal classes detected by Artin–Rees truncation. -/
lemma LiftsArtin.formallySmooth [IsLocalRing S] [FormallySmooth k P] [Module.Free P Ω[P⁄k]]
    [Module.Finite P Ω[P⁄k]] (hl : LiftsArtin k S) (p : S →ₐ[k] k)
    (π : P →ₐ[k] S) (hπ : Function.Surjective π) : FormallySmooth k S := by
  let e := p.comp π
  let := π.toRingHom.toAlgebra
  let := p.toRingHom.toAlgebra
  let := e.toRingHom.toAlgebra
  have : IsScalarTower k P S := IsScalarTower.of_algebraMap_eq' π.comp_algebraMap.symm
  have : IsScalarTower P S k := IsScalarTower.of_algebraMap_eq' rfl
  have hp : Function.Surjective p := fun z ↦ ⟨_, ev_apply_algebraMap p z⟩
  have he : Function.Surjective e := fun z ↦ ⟨_, ev_apply_algebraMap e z⟩
  have hm : maximalIdeal S ≤ RingHom.ker (algebraMap S k) :=
    (ker_eq_maximalIdeal p.toRingHom hp).ge
  rw [FormallySmooth.iff_injective_cotangentComplexBaseChange P k hπ
    (IsNoetherian.noetherian _) hm, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective P _ k he y
  change cotangentComplexBaseChange k S P k ((1 : k) ⊗ₜ[P] x) = 0 at hy
  rw [cotangentComplexBaseChange_tmul, one_smul, kerToTensor_apply] at hy
  exact conormal_tensor_zero (ker_eq_maximalIdeal e.toRingHom he).ge _ x
    (conormal_of_lifting e π hπ hl x hy)

end MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes
