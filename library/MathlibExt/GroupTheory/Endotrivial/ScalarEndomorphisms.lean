/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Endotrivial.ProjectiveComplement
public import MathlibExt.GroupTheory.Endotrivial.NormRestriction
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Abel

/-!
# The scalar summand of the conjugation representation

For a finite-dimensional representation of a finite group over a field,
suppose a subgroup has order zero and index nonzero in the field. If the
identity differs from a rank-one projector by a norm on the subgroup, the
trace splits off the scalar line in the endomorphism representation with
projective complement.
-/

@[expose] public section

namespace Endotrivial

variable {G k V : Type} [Group G] [Field k] [AddCommGroup V] [Module k V]

private theorem conj_product (ρ : Representation k G V) (g : G) (A B : Module.End k V) :
    ρ.linHom ρ g (A * B) = ρ.linHom ρ g A * ρ.linHom ρ g B := by
  change ρ g * (A * B) * ρ g⁻¹ = ρ g * A * ρ g⁻¹ * (ρ g * B * ρ g⁻¹)
  simp only [mul_assoc]
  rw [← mul_assoc (ρ g⁻¹) (ρ g), ← map_mul, inv_mul_cancel, map_one, one_mul]

private theorem trace_conj (ρ : Representation k G V) (g : G) (A : Module.End k V) :
    LinearMap.trace k V (ρ.linHom ρ g A) = LinearMap.trace k V A := by
  change LinearMap.trace k V (ρ g * A * ρ g⁻¹) = _
  rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

private theorem conj_id (ρ : Representation k G V) (g : G) :
    ρ.linHom ρ g (1 : Module.End k V) = 1 := by
  change ρ g * 1 * ρ g⁻¹ = 1
  rw [mul_one, ← map_mul, mul_inv_cancel, map_one]

variable [FiniteDimensional k V]

private theorem rank_one (u : V) (v : V →ₗ[k] k) (f : Module.End k V) :
    let e := v.smulRight u
    e * f * e = LinearMap.trace k V (e * f) • e := by
  have h : v.smulRight u * f = (v ∘ₗ f).smulRight u := rfl
  dsimp only
  rw [h, LinearMap.trace_smulRight]
  ext x
  simp [mul_apply_eq_comp, smul_smul, mul_comm]

-- For e of rank one and c(f) = tr(e f), send T to the operator
-- f ↦ T f + e f T - c(f) T. Its value at 1-e is f ↦ f - c(f) 1.
-- Subtracting the scalar trace of the output then gives f ↦ f - tr(f) 1.
private theorem scalar_norm [Fintype G] (ρ : Representation k G V)
    (hc : (Fintype.card G : k) = 0)
    (u : V) (v : V →ₗ[k] k) (h : v u = 1)
    (ht : (1 : Module.End k V) - v.smulRight u ∈ LinearMap.range (ρ.linHom ρ).norm) :
    let σ := ρ.linHom ρ
    let tr := LinearMap.trace k V
    tr 1 = 1 ∧ LinearMap.id - tr.smulRight 1 ∈ LinearMap.range (σ.linHom σ).norm := by
  let σ := ρ.linHom ρ
  let tr := LinearMap.trace k V
  let e := v.smulRight u
  obtain ⟨T, hT⟩ := ht
  change σ.norm T = 1 - e at hT
  have he (g : G) : σ g e = e := by
    have h₁ : σ g (σ.norm T) = σ.norm T := σ.self_norm_apply g T
    rw [hT, map_sub, show σ g 1 = 1 from conj_id ρ g] at h₁
    exact sub_right_inj.mp h₁
  have htr (g : G) (f : Module.End k V) : tr (σ g f) = tr f := trace_conj ρ g f
  have h1 : tr 1 = 1 := by
    have hzero : tr (σ.norm T) = 0 := by
      rw [Representation.norm, LinearMap.sum_apply, map_sum]
      simp only [htr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, zero_mul]
    rw [hT, map_sub, show tr e = 1 from (LinearMap.trace_smulRight _ _).trans h] at hzero
    exact sub_eq_zero.mp hzero
  let c := tr ∘ₗ LinearMap.mulLeft k e
  let F (a : Module.End k V) := LinearMap.mulLeft k a +
    LinearMap.mulLeft k e ∘ₗ LinearMap.mulRight k a - c.smulRight a
  have hF (g : G) (f : Module.End k V) :
      σ g (F T (σ g⁻¹ f)) = F (σ g T) f := by
    have mul (a b : Module.End k V) : σ g (a * b) = σ g a * σ g b := conj_product ρ g a b
    have hf : σ g (σ g⁻¹ f) = f := by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel]; simp
    have hf' : c (σ g⁻¹ f) = c f := by
      change tr (e * σ g⁻¹ f) = tr (e * f)
      rw [← htr g (e * σ g⁻¹ f), mul, he, hf]
    change σ g (T * σ g⁻¹ f + e * (σ g⁻¹ f * T) - c (σ g⁻¹ f) • T) =
      σ g T * f + e * (f * σ g T) - c f • σ g T
    rw [map_sub, map_add, map_smul, mul, mul, mul, he, hf, hf']
  have ht' : (σ.linHom σ).norm (F T) = LinearMap.id - c.smulRight 1 := by
    apply LinearMap.ext
    intro f
    rw [Representation.norm, LinearMap.sum_apply, LinearMap.sum_apply]
    change ∑ g, σ g (F T (σ g⁻¹ f)) = f - c f • 1
    simp only [hF]
    simp only [F, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
      LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smulRight_apply,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.smul_sum]
    rw [show ∑ g, σ g T = 1 - e by simpa [Representation.norm, LinearMap.sum_apply] using hT,
      sub_mul, mul_sub, mul_sub, mul_one, one_mul, ← mul_assoc e f e, smul_sub]
    have hefe : e * f * e = c f • e := rank_one u v f
    rw [hefe]
    abel
  let J : Module.End k (Module.End k V) := LinearMap.id - tr.smulRight 1
  have hJ (g : G) (f : Module.End k V) : J (σ g f) = σ g (J f) := by
    change σ g f - tr (σ g f) • 1 = σ g (f - tr f • 1)
    rw [htr, map_sub, map_smul, show σ g 1 = 1 from conj_id ρ g]
  refine ⟨h1, ?_⟩
  have hnorm := norm_sandwich σ σ LinearMap.id J (fun _ _ => rfl) hJ ⟨F T, ht'⟩
  have eq : J ∘ₗ (LinearMap.id - c.smulRight 1) ∘ₗ LinearMap.id = J := by
    apply LinearMap.ext
    intro f
    change J (f - c f • 1) = J f
    have hJ1 : J 1 = 0 := by
      change (1 : Module.End k V) - tr 1 • 1 = 0
      rw [h1, one_smul, sub_self]
    rw [map_sub, map_smul, hJ1, smul_zero, sub_zero]
  rw [eq] at hnorm
  exact hnorm

/-- Let `M` be a finite-dimensional representation of a finite group over a
field. Suppose a subgroup `H` has order zero and index nonzero in the field.
If the identity minus the projector `x ↦ v(x) u`, with `v(u) = 1`, is in
the norm image for conjugation by `H`, then the internal endomorphism
representation of `M` is isomorphic to the trivial line plus a projective
representation. -/
theorem scalar_complement [Finite G] (M : Rep.{0} k G) [FiniteDimensional k M]
    (H : Subgroup G) [Fintype H] (hc : (Fintype.card H : k) = 0) (hi : (H.index : k) ≠ 0)
    (u : M) (v : M →ₗ[k] k) (h : v u = 1) (ht : (1 : Module.End k M) - v.smulRight u ∈
      LinearMap.range (Representation.norm ((M.ρ.linHom M.ρ).comp H.subtype))) :
    ∃ P : Rep.{0} k G, CategoryTheory.Projective P ∧
      Nonempty ((CategoryTheory.ihom M).obj M ≅
        CategoryTheory.Limits.biprod (Rep.trivial k G k) P) := by
  let := Fintype.ofFinite G
  let σ := M.ρ.linHom M.ρ
  let tr := LinearMap.trace k M
  obtain ⟨h1, hn⟩ := scalar_norm (M.ρ.comp H.subtype) hc u v h ht
  have hid (g : G) : σ g (1 : Module.End k M) = 1 := conj_id M.ρ g
  have htr (g : G) (f : Module.End k M) : tr (σ g f) = tr f := trace_conj M.ρ g f
  refine (complement_iff _ _).mpr
    ⟨LinearMap.toSpanSingleton k (Module.End k M) 1, tr, ?_, htr, ?_, ?_⟩
  · intro g x
    change x • (1 : Module.End k M) = σ g (x • 1)
    rw [map_smul, hid]
  · intro x
    change tr (x • 1) = x
    rw [map_smul, show tr 1 = 1 from h1, smul_eq_mul, mul_one]
  · let J : Module.End k (Module.End k M) := LinearMap.id - tr.smulRight 1
    change J ∈ LinearMap.range (σ.linHom σ).norm
    refine norm_of_restriction (σ.linHom σ) H hi (x := J) ?_ hn
    intro g
    apply LinearMap.ext
    intro f
    change σ g (σ g⁻¹ f - tr (σ g⁻¹ f) • 1) = f - tr f • 1
    rw [map_sub, htr, map_smul, hid, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
    rfl

end Endotrivial
