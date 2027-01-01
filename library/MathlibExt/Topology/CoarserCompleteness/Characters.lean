/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Group.CompactOpen
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import MathlibExt.LinearAlgebra.Eigenspace.CommonEigenvector
import MathlibExt.Topology.Algebra.PeterWeyl

/-!
# Characters of compact abelian groups

A common eigenvector in the range of the difference from the identity turns a separating
unitary representation into a separating circle character.
-/

open Matrix
open scoped ComplexOrder

namespace CoarserCompleteness

private theorem unitary_pair {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A ∈ unitaryGroup (Fin n) ℂ) (u v : Fin n → ℂ) :
    star (A *ᵥ u) ⬝ᵥ (A *ᵥ v) = star u ⬝ᵥ v := by
  have h : Aᴴ * A = 1 := Unitary.star_mul_self_of_mem hA
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]

private theorem moving_eigenvector {G : Type*} [AddCommGroup G] {n : ℕ}
    (ρ : G → Matrix (Fin n) (Fin n) ℂ) (hm : ∀ a b, ρ (a + b) = ρ a * ρ b)
    (hu : ∀ a, ρ a ∈ unitaryGroup (Fin n) ℂ) (x : G) (hx : ρ x ≠ 1) :
    ∃ (c : G → ℂ) (v : Fin n → ℂ), v ≠ 0 ∧ (∀ a, ρ a *ᵥ v = c a • v) ∧ c x ≠ 1 := by
  let T := fun g => (ρ g).toLin'
  have comm (a b : G) (v : Fin n → ℂ) : T a (T b v) = T b (T a v) := by
    simp only [T, toLin'_apply, mulVec_mulVec, ← hm, add_comm a b]
  let E := LinearMap.range (T x - LinearMap.id)
  have : Nontrivial E := by
    apply Submodule.nontrivial_iff_ne_bot.mpr
    intro h
    apply hx
    apply toLin'.injective
    rw [toLin'_one]
    exact sub_eq_zero.mp (LinearMap.range_eq_bot.mp h)
  have inv (a : G) : ∀ v ∈ E, T a v ∈ E := by
    rintro _ ⟨w, rfl⟩
    exact ⟨T a w, by simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, comm x a]⟩
  let S := fun a => (T a).restrict (inv a)
  have hc (a b : G) : Commute (S a) (S b) := by
    ext v : 1
    exact Subtype.ext (comm a b v)
  obtain ⟨c, v, hv, he⟩ := Module.End.exists_common_eigenvector_of_commute S hc
  have hv' : (v : Fin n → ℂ) ≠ 0 := fun h => hv (Subtype.ext h)
  have he' (a : G) : ρ a *ᵥ v.val = c a • v.val := congrArg Subtype.val (he a)
  refine ⟨c, v, hv', he', fun h => hv' (dotProduct_star_self_eq_zero.mp ?_)⟩
  obtain ⟨w, hw⟩ := v.property
  change ρ x *ᵥ w - w = v.val at hw
  have hp := unitary_pair (hu x) v.val w
  rw [he', h, one_smul] at hp
  calc
    _ = star v.val ⬝ᵥ (ρ x *ᵥ w - w) := by rw [hw]
    _ = 0 := by rw [dotProduct_sub, hp, sub_self]

/-- Continuous characters to the additive unit circle separate every nonzero point from zero
in a compact Hausdorff abelian group. -/
public theorem compact_character {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] {x : G} (hx : x ≠ 0) :
    ∃ χ : G →ₜ+ AddCircle (1 : ℝ), χ x ≠ 0 := by
  have : T2Space (Multiplicative G) := ‹T2Space G›
  have : CompactSpace (Multiplicative G) := ‹CompactSpace G›
  obtain ⟨n, _, r, hr, h1, hm, hu, hn⟩ :=
    MathlibExt.Topology.Algebra.PeterWeylWanted.peter_weyl_point_separation
      (show Multiplicative.ofAdd x ≠ 1 from hx)
  let ρ : G → Matrix (Fin n) (Fin n) ℂ := fun a => r (.ofAdd a)
  have hρ : Continuous ρ := hr
  have mul (a b) : ρ (a + b) = ρ a * ρ b := hm _ _
  obtain ⟨c, v, hv, he, hc⟩ := moving_eigenvector ρ mul (fun a => hu _) x (h1 ▸ hn)
  have norm (a : G) : ‖c a‖ = 1 := by
    have h : star (ρ a *ᵥ v) ⬝ᵥ (ρ a *ᵥ v) = star v ⬝ᵥ v := unitary_pair (hu _) v v
    rw [he, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc] at h
    have h' := mul_right_cancel₀ (mt dotProduct_star_self_eq_zero.mp hv) (h.trans (one_mul _).symm)
    have h'' := congrArg (fun z : ℂ => ‖z‖) h'
    rw [norm_mul, norm_star, norm_one] at h''
    nlinarith [norm_nonneg (c a)]
  let d : G → Circle := fun a => ⟨c a, by
    change c a ∈ Metric.sphere (0 : ℂ) 1
    simpa [Metric.mem_sphere] using norm a⟩
  have hd : Continuous d := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    change v i ≠ 0 at hi
    apply Continuous.subtype_mk
    have h : c = fun a => (ρ a *ᵥ v) i / v i := by
      funext a
      rw [he, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hi]
    rw [h]
    exact ((continuous_apply i).comp (hρ.matrix_mulVec continuous_const)).div_const _
  have dm (a b : G) : d (a + b) = d a * d b := by
    apply Circle.ext
    change c (a + b) = c a * c b
    apply smul_left_injective ℂ hv
    change c (a + b) • v = (c a * c b) • v
    rw [← he, mul, ← mulVec_mulVec, he, mulVec_smul, he, mul_comm, mul_smul]
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  have de (a b : G) : e.symm (d (a + b)) = e.symm (d a) + e.symm (d b) := by
    apply e.injective
    rw [e.apply_symm_apply, dm]
    have heq (u : AddCircle (1 : ℝ)) : e u = u.toCircle :=
      AddCircle.homeomorphCircle_apply _ _
    rw [heq, AddCircle.toCircle_add, ← heq, ← heq, e.apply_symm_apply, e.apply_symm_apply]
  refine ⟨⟨AddMonoidHom.mk' (fun a => e.symm (d a)) de, e.symm.continuous.comp hd⟩, ?_⟩
  change e.symm (d x) ≠ 0
  intro h
  have h' : d x = 1 := by
    rw [e.symm_apply_eq.mp h, show e 0 = AddCircle.toCircle (0 : AddCircle (1 : ℝ)) from
      AddCircle.homeomorphCircle_apply _ _, AddCircle.toCircle_zero]
  exact hc (congrArg (fun z : Circle => (z : ℂ)) h')

end CoarserCompleteness
