/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidVDescent.Gluing
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Tensor products of extensions of valuation rings

* `exists_common_approx`: elements of two faithfully flat algebras which are congruent modulo `r` in
  the tensor product are both congruent modulo `r` to one element of the base ring.
* `bijective_pow_tensorProduct`: the tensor product of two perfect algebras over a perfect ring of
  characteristic `p` is perfect.
* `faithfullyFlat_valuationSubringMap`: an extension of valuation rings is faithfully flat.
-/

@[expose] public noncomputable section

open NNReal TensorProduct

namespace MathlibExt.AlgebraicGeometry.PerfectoidVDescent

universe u

section Descent
variable {R S₁ S₂ : Type u} [CommRing R] [CommRing S₁] [CommRing S₂] [Algebra R S₁] [Algebra R S₂]

/-- Let `S₁` and `S₂` be faithfully flat commutative algebras over a commutative ring `R`, and let
`r : R`, `α : S₁` and `β : S₂`. If `α ⊗ 1 - 1 ⊗ β` is a multiple of `r` in `S₁ ⊗[R] S₂`, then there
is `a : R` such that `α - a` is a multiple of `r` in `S₁` and `β - a` is a multiple of `r` in `S₂`.
-/
theorem exists_common_approx [Module.FaithfullyFlat R S₁] [Module.FaithfullyFlat R S₂] (r : R)
    {α : S₁} {β : S₂} {z : S₁ ⊗[R] S₂} (h : α ⊗ₜ[R] (1 : S₂) - (1 : S₁) ⊗ₜ[R] β = r • z) :
    ∃ a : R, (∃ s : S₁, α - algebraMap R S₁ a = r • s) ∧
      ∃ s : S₂, β - algebraMap R S₂ a = r • s := by
  let I : Submodule R S₁ := (LinearMap.lsmul R S₁ r).range ⊔ (Algebra.linearMap R S₁).range
  have h1 : (I.mkQ α) ⊗ₜ[R] (1 : S₂) = 0 := by
    have h2 := congrArg (I.mkQ.rTensor S₂) h
    rw [map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, map_smul] at h2
    have h3 : I.mkQ (1 : S₁) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_sup_right ⟨1, by simp⟩
    have h4 : ∀ w : (S₁ ⧸ I) ⊗[R] S₂, r • w = 0 := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul q s =>
        obtain ⟨x, rfl⟩ := I.mkQ_surjective q
        rw [TensorProduct.smul_tmul', ← map_smul]
        have : I.mkQ (r • x) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact Submodule.mem_sup_left ⟨x, by simp⟩
        rw [this, TensorProduct.zero_tmul]
      | add x y hx hy => rw [smul_add, hx, hy, add_zero]
    rw [h3, TensorProduct.zero_tmul, sub_zero, h4] at h2
    exact h2
  have h5 : I.mkQ α = 0 := by
    have h6 := congrArg (TensorProduct.comm R _ _) h1
    rw [TensorProduct.comm_tmul, map_zero] at h6
    exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff R _ _).1 h6
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h5
  obtain ⟨_, ⟨s, rfl⟩, _, ⟨a, rfl⟩, hsa⟩ := Submodule.mem_sup.1 h5
  have hα : α - algebraMap R S₁ a = r • s := by
    rw [← hsa]; simp
  refine ⟨a, ⟨s, hα⟩, ?_⟩
  let J : Submodule R S₂ := (LinearMap.lsmul R S₂ r).range
  have h7 : (1 : S₁) ⊗ₜ[R] (β - algebraMap R S₂ a) = r • (s ⊗ₜ[R] (1 : S₂) - z) := by
    have h8 : (algebraMap R S₁ a) ⊗ₜ[R] (1 : S₂) = (1 : S₁) ⊗ₜ[R] (algebraMap R S₂ a) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    have h9 : α ⊗ₜ[R] (1 : S₂) = (algebraMap R S₁ a) ⊗ₜ[R] (1 : S₂) + r • (s ⊗ₜ[R] (1 : S₂)) := by
      rw [TensorProduct.smul_tmul', ← hα, ← TensorProduct.add_tmul, add_sub_cancel]
    rw [TensorProduct.tmul_sub, smul_sub, ← h, h9, ← h8]
    abel
  have h10 : (1 : S₁) ⊗ₜ[R] (J.mkQ (β - algebraMap R S₂ a)) = 0 := by
    have h11 := congrArg (J.mkQ.lTensor S₁) h7
    rw [LinearMap.lTensor_tmul, map_smul] at h11
    rw [h11]
    have h4 : ∀ w : S₁ ⊗[R] (S₂ ⧸ J), r • w = 0 := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul s q =>
        obtain ⟨x, rfl⟩ := J.mkQ_surjective q
        rw [← TensorProduct.tmul_smul, ← map_smul]
        have : J.mkQ (r • x) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨x, by simp⟩
        rw [this, TensorProduct.tmul_zero]
      | add x y hx hy => rw [smul_add, hx, hy, add_zero]
    exact h4 _
  have h12 := (Module.FaithfullyFlat.one_tmul_eq_zero_iff R _ _).1 h10
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h12
  obtain ⟨s', hs'⟩ := h12
  exact ⟨s', by rw [← hs']; simp⟩

end Descent

section PerfectTensor
variable {p : ℕ} [hp : Fact p.Prime]
variable {R S₁ S₂ : Type u} [CommRing R] [CommRing S₁] [CommRing S₂] [Algebra R S₁] [Algebra R S₂]

/-- Let `S₁` and `S₂` be commutative algebras over a commutative ring `R`, and let `f₁ : S₁ →+* T`
and `f₂ : S₂ →+* T` be ring homomorphisms to a commutative ring which agree on the images of the
elements of `R`. Then there is a ring homomorphism `g : S₁ ⊗[R] S₂ →+* T` with `g (s ⊗ 1) = f₁ s`
for every `s : S₁` and `g (1 ⊗ s) = f₂ s` for every `s : S₂`. -/
theorem exists_tensorProduct_lift {T : Type*} [CommRing T] (f₁ : S₁ →+* T) (f₂ : S₂ →+* T)
    (hf : ∀ r, f₁ (algebraMap R S₁ r) = f₂ (algebraMap R S₂ r)) :
    ∃ g : S₁ ⊗[R] S₂ →+* T, (∀ s, g (s ⊗ₜ[R] 1) = f₁ s) ∧ ∀ s, g (1 ⊗ₜ[R] s) = f₂ s := by
  let : Algebra R T := (f₁.comp (algebraMap R S₁)).toAlgebra
  let F₁ : S₁ →ₐ[R] T := { f₁ with commutes' := fun r ↦ rfl }
  let F₂ : S₂ →ₐ[R] T := { f₂ with commutes' := fun r ↦ (hf r).symm }
  refine ⟨(Algebra.TensorProduct.productMap F₁ F₂ : S₁ ⊗[R] S₂ →+* T), fun s ↦ ?_, fun s ↦ ?_⟩
  · simp [F₁]
  · simp [F₂]

/-- The automorphism `a ↦ a ^ p` of a commutative ring in which the prime `p` is zero and every
element has exactly one `p`-th root. The zero ring is allowed. -/
def frobeniusAut (hpR : (p : R) = 0) (hR : Function.Bijective fun a : R ↦ a ^ p) : R ≃+* R :=
  RingEquiv.ofBijective
    ({ toFun := fun a : R ↦ a ^ p
       map_one' := one_pow _
       map_mul' := fun a b ↦ mul_pow a b p
       map_zero' := zero_pow hp.out.ne_zero
       map_add' := fun a b ↦ by simpa using add_pow_prime_pow hpR a b 1 } : R →+* R) hR

/-- In a commutative ring in which the prime `p` is zero and every element has exactly one `p`-th
root, the ring homomorphism which sends an element to its `p`-th root, the inverse of
`frobeniusAut`. -/
def frobeniusInv (hpR : (p : R) = 0) (hR : Function.Bijective fun a : R ↦ a ^ p) : R →+* R :=
  (frobeniusAut hpR hR).symm

/-- In a commutative ring in which the prime `p` is zero and every element has exactly one `p`-th
root, the `p`-th power of `frobeniusInv _ _ a` is `a`. -/
theorem frobeniusInv_pow (hpR : (p : R) = 0) (hR : Function.Bijective fun a : R ↦ a ^ p) (a : R) :
    frobeniusInv hpR hR a ^ p = a :=
  (frobeniusAut hpR hR).apply_symm_apply a

/-- In a commutative ring in which the prime `p` is zero and every element has exactly one `p`-th
root, `frobeniusInv _ _ (a ^ p) = a`. -/
theorem frobeniusInv_of_pow (hpR : (p : R) = 0) (hR : Function.Bijective fun a : R ↦ a ^ p)
    (a : R) : frobeniusInv hpR hR (a ^ p) = a :=
  hR.1 (frobeniusInv_pow hpR hR _)

private theorem map_frobeniusInv {S : Type*} [CommRing S] (hpR : (p : R) = 0)
    (hR : Function.Bijective fun a : R ↦ a ^ p) (hpS : (p : S) = 0)
    (hS : Function.Bijective fun a : S ↦ a ^ p) (φ : R →+* S) (a : R) :
    φ (frobeniusInv hpR hR a) = frobeniusInv hpS hS (φ a) := by
  apply hS.1
  change φ (frobeniusInv hpR hR a) ^ p = frobeniusInv hpS hS (φ a) ^ p
  rw [← map_pow, frobeniusInv_pow, frobeniusInv_pow]

/-- Let `p` be a prime and let `S₁` and `S₂` be commutative algebras over a commutative ring `R`
with `p = 0`. If every element of `R`, every element of `S₁` and every element of `S₂` has exactly
one `p`-th root, then so does every element of `S₁ ⊗[R] S₂`. -/
theorem bijective_pow_tensorProduct (hpR : (p : R) = 0)
    (hR : Function.Bijective fun a : R ↦ a ^ p) (h₁ : Function.Bijective fun a : S₁ ↦ a ^ p)
    (h₂ : Function.Bijective fun a : S₂ ↦ a ^ p) :
    Function.Bijective fun a : S₁ ⊗[R] S₂ ↦ a ^ p := by
  have hp₁ : (p : S₁) = 0 := by rw [← map_natCast (algebraMap R S₁), hpR, map_zero]
  have hp₂ : (p : S₂) = 0 := by rw [← map_natCast (algebraMap R S₂), hpR, map_zero]
  have hpT : (p : S₁ ⊗[R] S₂) = 0 := by
    rw [← map_natCast (algebraMap R (S₁ ⊗[R] S₂)), hpR, map_zero]
  let i₁ : S₁ →+* S₁ ⊗[R] S₂ := (Algebra.TensorProduct.includeLeft : S₁ →ₐ[R] S₁ ⊗[R] S₂)
  let i₂ : S₂ →+* S₁ ⊗[R] S₂ := (Algebra.TensorProduct.includeRight : S₂ →ₐ[R] S₁ ⊗[R] S₂)
  obtain ⟨g, hg₁, hg₂⟩ := exists_tensorProduct_lift (R := R)
    (i₁.comp (frobeniusInv hp₁ h₁)) (i₂.comp (frobeniusInv hp₂ h₂)) (fun r ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, ← map_frobeniusInv hpR hR hp₁ h₁,
        ← map_frobeniusInv hpR hR hp₂ h₂]
      exact (Algebra.TensorProduct.algebraMap_apply _).symm.trans
        (Algebra.TensorProduct.algebraMap_apply' _))
  have h3 : ∀ a b, a ⊗ₜ[R] b = i₁ a * i₂ b := fun a b ↦ by simp [i₁, i₂]
  have hg₁' : ∀ s, g (i₁ s) = i₁ (frobeniusInv hp₁ h₁ s) := hg₁
  have hg₂' : ∀ s, g (i₂ s) = i₂ (frobeniusInv hp₂ h₂ s) := hg₂
  have hgF : ∀ x : S₁ ⊗[R] S₂, g (x ^ p) = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [h3, mul_pow, map_mul, ← map_pow, ← map_pow, hg₁', hg₂', frobeniusInv_of_pow,
        frobeniusInv_of_pow]
    | add x y hx hy =>
      have := add_pow_prime_pow hpT x y 1
      rw [pow_one] at this
      rw [this, map_add, hx, hy]
  have hFg : ∀ x : S₁ ⊗[R] S₂, g x ^ p = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [h3, map_mul, mul_pow, hg₁', hg₂', ← map_pow i₁, ← map_pow i₂, frobeniusInv_pow,
        frobeniusInv_pow]
    | add x y hx hy =>
      have := add_pow_prime_pow hpT (g x) (g y) 1
      rw [pow_one] at this
      rw [map_add, this, hx, hy]
  exact ⟨fun x y hxy ↦ by rw [← hgF x, ← hgF y]; exact congrArg g hxy, fun x ↦ ⟨g x, hFg x⟩⟩

end PerfectTensor

section ValuationSubring
variable {k K : Type u} [Field k] [Field K]

/-- The ring homomorphism from a valuation subring `A` of `k` to a valuation subring `B` of `K`
induced by a homomorphism of fields `φ : k →+* K` with `φ x ∈ B ↔ x ∈ A` for every `x`. -/
def valuationSubringMap (A : ValuationSubring k) (B : ValuationSubring K) (φ : k →+* K)
    (hφ : ∀ x, φ x ∈ B ↔ x ∈ A) : A →+* B :=
  (φ.comp A.subtype).codRestrict B.toSubring fun a ↦ (hφ a).2 a.2

/-- Let `φ : k →+* K` be a homomorphism of fields, and let `A` and `B` be valuation subrings of `k`
and `K` with `φ x ∈ B ↔ x ∈ A` for every `x`. Then `B` is faithfully flat over `A`. -/
theorem faithfullyFlat_valuationSubringMap (A : ValuationSubring k) (B : ValuationSubring K)
    (φ : k →+* K) (hφ : ∀ x, φ x ∈ B ↔ x ∈ A) :
    letI := (valuationSubringMap A B φ hφ).toAlgebra
    Module.FaithfullyFlat A B := by
  let := (valuationSubringMap A B φ hφ).toAlgebra
  have hinj : Function.Injective (algebraMap A B) := by
    intro a b hab
    have h1 : φ a = φ b := congrArg (Subtype.val) hab
    exact Subtype.ext (φ.injective h1)
  have hflat : Module.Flat A B := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
      ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    exact Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have hloc : IsLocalHom (algebraMap A B) := by
    refine ⟨fun a ha ↦ ?_⟩
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    have h1 : φ a * (b : K) = 1 := congrArg Subtype.val hb
    have h2 : φ (a : k)⁻¹ = b := by
      rw [map_inv₀]
      exact inv_eq_of_mul_eq_one_right h1
    have h3 : (a : k)⁻¹ ∈ A := (hφ _).1 (by rw [h2]; exact b.2)
    have h4 : (a : k) ≠ 0 := by
      intro h
      rw [h, map_zero, zero_mul] at h1
      exact zero_ne_one h1
    exact isUnit_iff_exists_inv.2 ⟨⟨_, h3⟩, Subtype.ext (mul_inv_cancel₀ h4)⟩
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

end ValuationSubring

section TensorFlat
variable {R S₁ S₂ : Type u} [CommRing R] [CommRing S₁] [CommRing S₂] [Algebra R S₁] [Algebra R S₂]
  [Module.FaithfullyFlat R S₁] [Module.FaithfullyFlat R S₂]

private theorem faithfullyFlat_tensorProduct : Module.FaithfullyFlat R (S₁ ⊗[R] S₂) :=
  Module.FaithfullyFlat.trans R S₁ (S₁ ⊗[R] S₂)

/-- Let `S₁` and `S₂` be faithfully flat commutative algebras over an integral domain `R`. If
`r : R` is nonzero and `x : S₁ ⊗[R] S₂` satisfies `r • x = 0`, then `x = 0`. -/
theorem eq_zero_of_smul_tensorProduct [IsDomain R] {r : R} (hr : r ≠ 0) {x : S₁ ⊗[R] S₂}
    (hx : r • x = 0) : x = 0 := by
  have := faithfullyFlat_tensorProduct (R := R) (S₁ := S₁) (S₂ := S₂)
  have h1 : Module.IsTorsionFree R (S₁ ⊗[R] S₂) :=
    Submodule.isTorsionFree_iff_torsion_eq_bot.2 Module.Flat.torsion_eq_bot
  exact (smul_eq_zero.1 hx).resolve_left hr

/-- Let `S₁` and `S₂` be faithfully flat commutative algebras over a commutative ring `R`. If
`r : R` and `x : S₁ ⊗[R] S₂` satisfy `r • x = 1`, then `r` is a unit of `R`. -/
theorem isUnit_of_smul_eq_one_tensorProduct {r : R} {x : S₁ ⊗[R] S₂} (hx : r • x = 1) :
    IsUnit r := by
  have := faithfullyFlat_tensorProduct (R := R) (S₁ := S₁) (S₂ := S₂)
  have h1 : IsUnit (algebraMap R (S₁ ⊗[R] S₂) r) :=
    isUnit_iff_exists_inv.2 ⟨x, by rw [← Algebra.smul_def, hx]⟩
  exact h1.of_map

end TensorFlat

end MathlibExt.AlgebraicGeometry.PerfectoidVDescent
