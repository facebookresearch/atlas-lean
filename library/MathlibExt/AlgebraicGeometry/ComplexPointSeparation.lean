/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ComplexAnalytification
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Unramified.Finite
public import Mathlib.RingTheory.RingHom.Unramified

import Mathlib.Topology.Algebra.Field

/-!
# Regular functions separate complex points

A complex point of an affine open is determined by the values of the regular functions there. If the
ring of regular functions is unramified over a ring, then near every complex point a point is
already determined by the values of the functions that come from that ring.
-/

public section

open CategoryTheory TopologicalSpace
open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.ComplexPointSeparation

open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification

variable {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)}

/-- A complex point of an affine open is determined by the values of the regular functions on it. -/
theorem eq_of_forall_eval_eq {V : Y.Opens} (hV : IsAffineOpen V) {p q : ComplexPoints y}
    (hp : p.Mem V) (hq : q.Mem V)
    (h : ∀ s : Γ(Y, V), ComplexPoints.eval s p hp = ComplexPoints.eval s q hq) : p = q := by
  apply ComplexPoints.ext
  have h₁ : p.hom.appLE V ⊤ hp.ge = q.hom.appLE V ⊤ hq.ge := by
    ext s
    exact (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.injective (h s)
  have h₂ := hV.SpecMap_appLE_fromSpec p.hom (isAffineOpen_top (Spec (.of ℂ))) hp.ge
  have h₃ := hV.SpecMap_appLE_fromSpec q.hom (isAffineOpen_top (Spec (.of ℂ))) hq.ge
  rw [h₁, h₃, IsAffineOpen.fromSpec_top, cancel_epi] at h₂
  exact h₂.symm

/-- Let `A` be an unramified algebra over `P`. There are finitely many pairs `(a, b)` of elements of
`A` such that `∑ φ a * φ b = 1` for every homomorphism `φ` to a field, and two homomorphisms `φ` and
`ψ` that agree on `P` are equal unless `∑ φ a * ψ b = 0`. -/
private theorem exists_finset_separating (P A : Type*) [CommRing P] [CommRing A] [Algebra P A]
    [Algebra.FormallyUnramified P A] [Algebra.EssFiniteType P A] (K : Type*) [Field K] :
    ∃ S : Finset (A × A), (∀ φ : A →+* K, ∑ i ∈ S, φ i.1 * φ i.2 = 1) ∧
      ∀ φ ψ : A →+* K, φ.comp (algebraMap P A) = ψ.comp (algebraMap P A) →
        ∑ i ∈ S, φ i.1 * ψ i.2 ≠ 0 → φ = ψ := by
  obtain ⟨t, ht, ht'⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct (R := P) (S := A) |>.1
    inferInstance
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset t
  refine ⟨S, fun φ ↦ ?_, fun φ ψ hφψ hne ↦ ?_⟩
  · have h := congrArg φ ht'
    simpa using h
  · let _ : Algebra P K := (φ.comp (algebraMap P A)).toAlgebra
    let φ' : A →ₐ[P] K := { φ with commutes' := fun _ ↦ rfl }
    let ψ' : A →ₐ[P] K := { ψ with commutes' := fun r ↦ (congr($hφψ r)).symm }
    ext s
    have h := congrArg (Algebra.TensorProduct.productMap φ' ψ') (ht s)
    rw [map_mul, map_sub, map_zero] at h
    have h₁ : Algebra.TensorProduct.productMap φ' ψ' (∑ i ∈ S, i.1 ⊗ₜ[P] i.2) =
        ∑ i ∈ S, φ i.1 * ψ i.2 := by
      simp [φ', ψ']
    rw [h₁, mul_eq_zero, or_iff_left hne] at h
    have h₂ : ψ s - φ s = 0 := by simpa [φ', ψ'] using h
    exact (sub_eq_zero.1 h₂).symm

/-- Let `V` be an affine open whose ring of functions is unramified over a ring `P`, and assume that
the functions coming from `P` are separated by a family of elements `u i`, in the sense that two
complex points of `V` with the same values `u i` have the same values on `P`. Then the `u i` are
injective on a neighbourhood of every complex point of `V`. -/
theorem exists_isOpen_injective {V : Y.Opens} (hV : IsAffineOpen V) {P ι : Type*} [CommRing P]
    (g : P →+* Γ(Y, V)) (hg : g.FormallyUnramified) (hg' : g.FiniteType) (u : ι → Γ(Y, V))
    (hu : ∀ (p q : ComplexPoints y) (hp : p.Mem V) (hq : q.Mem V),
      (∀ i, ComplexPoints.eval (u i) p hp = ComplexPoints.eval (u i) q hq) →
        ∀ r, ComplexPoints.eval (g r) p hp = ComplexPoints.eval (g r) q hq)
    (z : ComplexPoints y) (hz : z.Mem V) :
    ∃ N : Set (ComplexPoints y), IsOpen N ∧ z ∈ N ∧ N ⊆ {p | p.Mem V} ∧
      ∀ (p q : ComplexPoints y) (hp : p.Mem V) (hq : q.Mem V), p ∈ N → q ∈ N →
        (∀ i, ComplexPoints.eval (u i) p hp = ComplexPoints.eval (u i) q hq) → p = q := by
  let _ : Algebra P Γ(Y, V) := g.toAlgebra
  have : Algebra.FormallyUnramified P Γ(Y, V) := hg
  have : Algebra.FiniteType P Γ(Y, V) := hg'
  obtain ⟨S, hS₁, hS₂⟩ := exists_finset_separating P Γ(Y, V) ℂ
  let V' := {p : ComplexPoints y // p.Mem V}
  let D : V' × V' → ℂ := fun x ↦
    ∑ i ∈ S, ComplexPoints.eval i.1 x.1.1 x.1.2 * ComplexPoints.eval i.2 x.2.1 x.2.2
  have hD : Continuous D := by
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact ((ComplexPoints.continuous_eval V i.1).comp continuous_fst).mul
      ((ComplexPoints.continuous_eval V i.2).comp continuous_snd)
  let z' : V' := ⟨z, hz⟩
  have hDz : D (z', z') ≠ 0 := by
    have h : D (z', z') = 1 := hS₁ (ComplexPoints.evalHom z hz)
    rw [h]
    exact one_ne_zero
  obtain ⟨N₁, N₂, hN₁, hN₂, hz₁, hz₂, hN⟩ :=
    isOpen_prod_iff.1 (isOpen_ne.preimage hD) z' z' hDz
  refine ⟨Subtype.val '' (N₁ ∩ N₂),
    (ComplexPoints.isOpen_setOf_mem V).isOpenMap_subtype_val _ (hN₁.inter hN₂),
    ⟨z', ⟨hz₁, hz₂⟩, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨p, -, rfl⟩
    exact p.2
  · rintro _ _ hp hq ⟨p, hp', rfl⟩ ⟨q, hq', rfl⟩ h
    refine eq_of_forall_eval_eq hV hp hq fun s ↦ ?_
    have h₀ : D (p, q) ≠ 0 := hN (Set.mk_mem_prod hp'.1 hq'.2)
    have h₀' : ∑ i ∈ S, ComplexPoints.evalHom p.1 p.2 i.1 *
        ComplexPoints.evalHom q.1 q.2 i.2 ≠ 0 := by
      simpa only [ComplexPoints.evalHom_apply] using h₀
    have h₁ : ComplexPoints.evalHom p.1 p.2 = ComplexPoints.evalHom q.1 q.2 := by
      refine hS₂ _ _ (RingHom.ext fun r ↦ ?_) h₀'
      exact hu p.1 q.1 hp hq h r
    exact congr($h₁ s)

/-- A constant function on an open subset of the base takes the same value at all complex points. -/
private theorem eval_appLE_eq {U : (Spec (.of ℂ)).Opens} {V : Y.Opens} (e : V ≤ y ⁻¹ᵁ U)
    (r : Γ(Spec (.of ℂ), U)) (p q : ComplexPoints y) (hp : p.Mem V) (hq : q.Mem V) :
    ComplexPoints.eval (y.appLE U V e r) p hp = ComplexPoints.eval (y.appLE U V e r) q hq := by
  have key (f f' : Spec (.of ℂ) ⟶ Spec (.of ℂ)) (h : f = f') (i : ⊤ ≤ f ⁻¹ᵁ U) (i' : ⊤ ≤ f' ⁻¹ᵁ U) :
      f.appLE U ⊤ i = f'.appLE U ⊤ i' := by
    subst h
    rfl
  have h (p : ComplexPoints y) (hp : p.Mem V) : p.hom.appLE V ⊤ hp.ge (y.appLE U V e r) =
      (p.hom ≫ y).appLE U ⊤ (hp.ge.trans (p.hom.preimage_mono e)) r := by
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  simp only [ComplexPoints.eval]
  rw [h p hp, h q hq, key (p.hom ≫ y) (q.hom ≫ y) (by rw [p.hom_comp, q.hom_comp])]

/-- **Étale coordinates near a complex point.** On a scheme that is smooth of relative dimension `d`
over the complex numbers, every complex point has an affine open neighbourhood with `d` regular
functions whose values determine the points of an analytic neighbourhood. -/
theorem exists_injective_coordinates (d : ℕ) [SmoothOfRelativeDimension d y] (z : ComplexPoints y) :
    ∃ (V : Y.Opens) (_ : IsAffineOpen V) (_ : z.Mem V) (u : Fin d → Γ(Y, V))
      (N : Set (ComplexPoints y)), IsOpen N ∧ z ∈ N ∧ N ⊆ {p | p.Mem V} ∧
      ∀ (p q : ComplexPoints y) (hp : p.Mem V) (hq : q.Mem V), p ∈ N → q ∈ N →
        (∀ i, ComplexPoints.eval (u i) p hp = ComplexPoints.eval (u i) q hq) → p = q := by
  obtain ⟨U, hU, V, hV, hz, e, he⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := y)
      z.schemePoint
  obtain ⟨g, hg, hg'⟩ := he.exists_etale_mvPolynomial
  have hz' : z.Mem V := (ComplexPoints.schemePoint_mem_iff z V).1 hz
  obtain ⟨N, hN, hzN, hNV, hinj⟩ := exists_isOpen_injective hV g hg'.formallyUnramified
    (by algebraize [g]; exact inferInstanceAs (Algebra.FiniteType _ _))
    (fun i ↦ g (MvPolynomial.X i)) (fun p q hp hq h r ↦ by
      have h₁ : (ComplexPoints.evalHom p hp).comp g = (ComplexPoints.evalHom q hq).comp g := by
        refine MvPolynomial.ringHom_ext (fun r ↦ ?_) h
        have h₂ : g (MvPolynomial.C r) = y.appLE U V e r := congr($hg r)
        simp only [RingHom.comp_apply, h₂, ComplexPoints.evalHom_apply]
        exact eval_appLE_eq e r p q hp hq
      exact congr($h₁ r)) z hz'
  exact ⟨V, hV, hz', _, N, hN, hzN, hNV, hinj⟩

end MathlibExt.AlgebraicGeometry.ComplexPointSeparation
