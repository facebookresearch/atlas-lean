/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.BabuskaBrezzi
public import MathlibExt.Analysis.InnerProductSpace.BanachNecasBabuska
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The Babuška–Brezzi theorem for saddle-point problems

This module proves
`MathlibExt.Analysis.InnerProductSpace.BabuskaBrezzi.wellPosed_iff_and_estimates`: on real
Hilbert spaces `V` and `Q`, the mixed problem `a u w + b w p = f w`, `b u q = g q` is well
posed if and only if the restriction of `a` to the constraint kernel satisfies the inf–sup
condition and right nondegeneracy and the flipped form `b` satisfies the inf–sup condition;
under these conditions the solution obeys the classical a priori estimates.

The proof of sufficiency first lifts `g` through `b` by a Lax–Milgram argument on
`(p, q) ↦ ⟪T p, T q⟫`, where `T` is the Riesz operator of the flipped form; it then solves
the kernel problem with the Banach–Nečas–Babuška theorem and recovers the multiplier from
the closed range of `T`. Necessity uses the open mapping theorem for the block operator and
the Hahn–Banach extension theorem.

## References

* J.-L. Guermond, *Math 661: Well-posedness and saddle point problems*, Chapter 30,
  Theorems 30.1–30.2.
-/

@[expose] public section

open scoped InnerProductSpace

namespace MathlibExt.Analysis.InnerProductSpace.BabuskaBrezzi

open BanachNecasBabuska

section Helpers

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- The inf–sup condition for the flipped form lets every `g` be lifted through `b`, with
the bound `β⁻¹ * ‖g‖`. -/
private theorem exists_apply_eq_of_flip {b : V →L[ℝ] Q →L[ℝ] ℝ} {β : ℝ} (hβ : 0 < β)
    (hb : ∀ p : Q, β * ‖p‖ ≤ ‖b.flip p‖) (g : Q →L[ℝ] ℝ) :
    ∃ u : V, (∀ q : Q, b u q = g q) ∧ ‖u‖ ≤ β⁻¹ * ‖g‖ := by
  set T := bilinearFormSharp b.flip with hT
  have hTn : ∀ p, β * ‖p‖ ≤ ‖T p‖ := fun p => by
    rw [hT, norm_bilinearFormSharp_apply]
    exact hb p
  have hTi : ∀ p w, ⟪T p, w⟫_ℝ = b w p := fun p w => by
    simp only [hT, bilinearFormSharp_apply, ContinuousLinearMap.flip_apply]
  let d : Q →L[ℝ] Q →L[ℝ] ℝ := (b.comp T).flip
  have hd : ∀ p q, d p q = ⟪T p, T q⟫_ℝ := fun p q => (hTi p (T q)).symm
  have hdp : ∀ p, d p p = ‖T p‖ ^ 2 := fun p => by rw [hd, real_inner_self_eq_norm_sq]
  have hInf : IsInfSup d := by
    refine ⟨β ^ 2, pow_pos hβ 2, fun p => ?_⟩
    rcases eq_or_lt_of_le (norm_nonneg p) with h0 | hpos
    · rw [← h0, mul_zero]
      exact norm_nonneg _
    · have h1 : β ^ 2 * ‖p‖ ^ 2 ≤ ‖d p‖ * ‖p‖ := by
        calc β ^ 2 * ‖p‖ ^ 2 = (β * ‖p‖) ^ 2 := by ring
          _ ≤ ‖T p‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hβ.le (norm_nonneg p)) (hTn p) 2
          _ = d p p := (hdp p).symm
          _ ≤ ‖d p p‖ := Real.le_norm_self _
          _ ≤ ‖d p‖ * ‖p‖ := (d p).le_opNorm p
      have h2 : (β ^ 2 * ‖p‖) * ‖p‖ ≤ ‖d p‖ * ‖p‖ := by nlinarith
      exact le_of_mul_le_mul_right h2 hpos
  have hNd : IsNondegenerate d := by
    intro y hy
    have h1 : ‖T y‖ ^ 2 = 0 := by
      rw [← hdp]
      exact hy y
    have h2 : ‖T y‖ = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h1
    have h3 := hTn y
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg y]) (norm_nonneg y))
  obtain ⟨p, hp, -⟩ := exists_unique_apply_eq hInf hNd g
  refine ⟨T p, fun q => ?_, ?_⟩
  · rw [← hTi q (T p), real_inner_comm, ← hd]
    exact hp q
  · have h1 : ‖T p‖ ^ 2 ≤ ‖g‖ * ‖p‖ := by
      rw [← hdp, hp]
      exact (Real.le_norm_self _).trans (g.le_opNorm p)
    have h2 := hTn p
    rw [le_inv_mul_iff₀ hβ]
    rcases eq_or_lt_of_le (norm_nonneg (T p)) with h0 | hpos
    · rw [← h0, mul_zero]
      exact norm_nonneg _
    · have h3 : β * ‖T p‖ * ‖T p‖ ≤ ‖g‖ * ‖T p‖ := by
        nlinarith [mul_le_mul_of_nonneg_left h1 hβ.le,
          mul_le_mul_of_nonneg_left h2 (norm_nonneg g)]
      exact le_of_mul_le_mul_right h3 hpos

/-- The inf–sup condition for the flipped form represents every functional vanishing on the
constraint kernel as `w ↦ b w p`, with the bound `β⁻¹ * ‖φ‖`. -/
private theorem exists_flip_eq {b : V →L[ℝ] Q →L[ℝ] ℝ} {β : ℝ} (hβ : 0 < β)
    (hb : ∀ p : Q, β * ‖p‖ ≤ ‖b.flip p‖) (φ : V →L[ℝ] ℝ)
    (hφ : ∀ w : V, b w = 0 → φ w = 0) :
    ∃ p : Q, (∀ w : V, b w p = φ w) ∧ ‖p‖ ≤ β⁻¹ * ‖φ‖ := by
  have hInf : IsInfSup b.flip := ⟨β, hβ, hb⟩
  set T := bilinearFormSharp b.flip with hT
  have hTi : ∀ p w, ⟪T p, w⟫_ℝ = b w p := fun p w => by
    simp only [hT, bilinearFormSharp_apply, ContinuousLinearMap.flip_apply]
  have hclosed : IsClosed (T.range : Set V) := sharp_isClosed_range hInf
  have : CompleteSpace T.range := hclosed.completeSpace_coe
  set r := (InnerProductSpace.toDual ℝ V).symm φ with hr
  have hrφ : ∀ w, ⟪r, w⟫_ℝ = φ w := fun w => InnerProductSpace.toDual_symm_apply
  have hmem : r ∈ T.range := by
    rw [← Submodule.orthogonal_orthogonal T.range, Submodule.mem_orthogonal]
    intro y hy
    have hby : b y = 0 := by
      ext q
      rw [← hTi q y, zero_apply]
      exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self (T : Q →ₗ[ℝ] V) q) hy
    rw [real_inner_comm, hrφ, hφ y hby]
  obtain ⟨p, hp⟩ := hmem
  have hp' : T p = r := hp
  refine ⟨p, fun w => by rw [← hTi, hp', hrφ], ?_⟩
  rw [le_inv_mul_iff₀ hβ]
  calc β * ‖p‖ ≤ ‖b.flip p‖ := hb p
    _ = ‖T p‖ := (norm_bilinearFormSharp_apply _ _).symm
    _ = ‖φ‖ := by rw [hp', hr, LinearIsometryEquiv.norm_map]

/-- Sufficiency with the a priori estimates. -/
private theorem exists_solution_estimates (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ v : LinearMap.ker b.toLinearMap, α * ‖v‖ ≤ ‖kernelForm a b v‖)
    (hnd : IsNondegenerate (kernelForm a b)) (hb : ∀ p : Q, β * ‖p‖ ≤ ‖b.flip p‖)
    (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ) :
    ∃ u p, IsSolution a b f g u p ∧
      ‖u‖ ≤ α⁻¹ * ‖f‖ + β⁻¹ * (1 + ‖a‖ / α) * ‖g‖ ∧
      ‖p‖ ≤ β⁻¹ * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
  have : CompleteSpace (LinearMap.ker b.toLinearMap) :=
    (ContinuousLinearMap.isClosed_ker b).completeSpace_coe
  obtain ⟨ug, hug, hugn⟩ := exists_apply_eq_of_flip hβ hb g
  let ψ : LinearMap.ker b.toLinearMap →L[ℝ] ℝ :=
    (f - a ug).comp (LinearMap.ker b.toLinearMap).subtypeL
  obtain ⟨u0, hu0, hu0n⟩ := exists_apply_eq_and_norm_le hα ha hnd ψ
  have hfa : ‖f - a ug‖ ≤ ‖f‖ + ‖a‖ * (β⁻¹ * ‖g‖) := by
    have h1 := a.le_opNorm ug
    have h2 := mul_le_mul_of_nonneg_left hugn (norm_nonneg a)
    linarith [norm_sub_le f (a ug)]
  have hψn : ‖ψ‖ ≤ ‖f‖ + ‖a‖ * (β⁻¹ * ‖g‖) := by
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hfa) fun w => ?_
    calc ‖ψ w‖ = ‖(f - a ug) (w : V)‖ := rfl
      _ ≤ ‖f - a ug‖ * ‖(w : V)‖ := (f - a ug).le_opNorm _
      _ ≤ (‖f‖ + ‖a‖ * (β⁻¹ * ‖g‖)) * ‖w‖ := mul_le_mul_of_nonneg_right hfa (norm_nonneg _)
  have hbu0 : b (u0 : V) = 0 := u0.property
  set u := (u0 : V) + ug with hu
  have hbu : ∀ q, b u q = g q := fun q => by
    rw [hu, map_add, add_apply, hbu0, zero_apply,
      zero_add, hug]
  let φ : V →L[ℝ] ℝ := f - a u
  have hφ : ∀ w : V, b w = 0 → φ w = 0 := by
    intro w hw
    have h : a (u0 : V) w = (f - a ug) w := hu0 ⟨w, hw⟩
    change (f - a u) w = 0
    rw [hu, map_add, sub_apply, add_apply, h,
      sub_apply]
    ring
  obtain ⟨p, hp, hpn⟩ := exists_flip_eq hβ hb φ hφ
  have hsol : IsSolution a b f g u p := by
    refine ⟨fun w => ?_, hbu⟩
    rw [hp w]
    change a u w + (f - a u) w = f w
    rw [sub_apply]
    ring
  have hu0n' : ‖(u0 : V)‖ ≤ α⁻¹ * (‖f‖ + ‖a‖ * (β⁻¹ * ‖g‖)) :=
    hu0n.trans (mul_le_mul_of_nonneg_left hψn (inv_nonneg.mpr hα.le))
  have hun : ‖u‖ ≤ α⁻¹ * ‖f‖ + β⁻¹ * (1 + ‖a‖ / α) * ‖g‖ := by
    calc ‖u‖ ≤ ‖(u0 : V)‖ + ‖ug‖ := norm_add_le _ _
      _ ≤ α⁻¹ * (‖f‖ + ‖a‖ * (β⁻¹ * ‖g‖)) + β⁻¹ * ‖g‖ := add_le_add hu0n' hugn
      _ = α⁻¹ * ‖f‖ + β⁻¹ * (1 + ‖a‖ / α) * ‖g‖ := by ring
  have hφn : ‖φ‖ ≤ ‖f‖ + ‖a‖ * ‖u‖ := by
    have h1 := a.le_opNorm u
    have h2 : ‖f - a u‖ ≤ ‖f‖ + ‖a u‖ := norm_sub_le f (a u)
    change ‖f - a u‖ ≤ ‖f‖ + ‖a‖ * ‖u‖
    linarith
  have hpn' : ‖p‖ ≤ β⁻¹ * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
    have h1 : ‖a‖ * ‖u‖ ≤ ‖a‖ * (α⁻¹ * ‖f‖ + β⁻¹ * (1 + ‖a‖ / α) * ‖g‖) :=
      mul_le_mul_of_nonneg_left hun (norm_nonneg a)
    calc ‖p‖ ≤ β⁻¹ * ‖φ‖ := hpn
      _ ≤ β⁻¹ * (‖f‖ + ‖a‖ * (α⁻¹ * ‖f‖ + β⁻¹ * (1 + ‖a‖ / α) * ‖g‖)) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hβ.le)
      _ = β⁻¹ * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by ring
  exact ⟨u, p, hsol, hun, hpn'⟩

end Helpers

section OpenMapping

variable {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]

/-- Well-posedness gives a bounded inverse of the block operator
`(u, p) ↦ (a u + b.flip p, b u)`, by the open mapping theorem. Only the Banach-space
structure of `V` and `Q` is used. -/
private theorem exists_norm_le_of_wellPosed (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (hW : ∀ (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ), ∃! z : V × Q, IsSolution a b f g z.1 z.2) :
    ∃ C > 0, ∀ (u : V) (p : Q), ‖u‖ ≤ C * max ‖a u + b.flip p‖ ‖b u‖ ∧
      ‖p‖ ≤ C * max ‖a u + b.flip p‖ ‖b u‖ := by
  let A : V × Q →L[ℝ] (V →L[ℝ] ℝ) × (Q →L[ℝ] ℝ) :=
    (a.comp (ContinuousLinearMap.fst ℝ V Q) + b.flip.comp (ContinuousLinearMap.snd ℝ V Q)).prod
      (b.comp (ContinuousLinearMap.fst ℝ V Q))
  have hsol : ∀ z : V × Q, IsSolution a b (A z).1 (A z).2 z.1 z.2 := fun _ =>
    ⟨fun _ => rfl, fun _ => rfl⟩
  have hsurj : Function.Surjective A := by
    rintro ⟨f, g⟩
    obtain ⟨z, hz, -⟩ := hW f g
    refine ⟨z, Prod.ext ?_ ?_⟩
    · ext w
      exact hz.1 w
    · ext q
      exact hz.2 q
  have hinj : Function.Injective A := by
    intro z₁ z₂ h
    obtain ⟨z, -, hz⟩ := hW (A z₁).1 (A z₁).2
    have h1 := hz z₁ (hsol z₁)
    have h2 := hz z₂ (by rw [h]; exact hsol z₂)
    exact h1.trans h2.symm
  obtain ⟨C, hC, hCb⟩ := A.exists_preimage_norm_le hsurj
  refine ⟨C, hC, fun u p => ?_⟩
  obtain ⟨z, hz, hzn⟩ := hCb (A (u, p))
  have hz' : z = (u, p) := hinj hz
  have hAup : A (u, p) = (a u + b.flip p, b u) := rfl
  rw [hz', hAup, Prod.norm_mk, Prod.norm_mk] at hzn
  exact max_le_iff.mp hzn

end OpenMapping

/-- **Babuška–Brezzi theorem for saddle-point problems.** On real Hilbert spaces `V` and `Q`,
let `a` and `b` be bounded bilinear forms on `V × V` and `V × Q`. The mixed equations
`a u w + b w p = f w` and `b u q = g q` have a unique solution `(u, p)` for every pair
of continuous linear functionals `f` and `g` if and only if `a` on the constraint kernel
satisfies a lower inf–sup bound and right nondegeneracy, and `b` satisfies a lower inf–sup
bound in the multiplier variable. The lower bounds use the dual norm, i.e., the supremum
of the absolute value on the closed unit ball. This formulation also covers the zero spaces.

If `a` is right nondegenerate on the constraint kernel, then for any positive lower bounds
`α` and `β` as above, the unique solution exists and satisfies
`‖u‖ ≤ α⁻¹ ‖f‖ + β⁻¹ (1 + ‖a‖ / α) ‖g‖` and
`‖p‖ ≤ β⁻¹ (1 + ‖a‖ / α) ‖f‖ + (‖a‖ / β²) (1 + ‖a‖ / α) ‖g‖`,
where `‖a‖` is the operator norm of the curried form.

See Guermond, *Math 661: Well-posedness and saddle point problems*, Theorems 30.1–30.2,
conditions (30.5)–(30.6), and estimates (30.7), specialized to Hilbert spaces. -/
public theorem wellPosed_iff_and_estimates
    {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    ((∀ (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ),
        ∃! z : V × Q, IsSolution a b f g z.1 z.2) ↔
      IsInfSup (kernelForm a b) ∧ IsNondegenerate (kernelForm a b) ∧ IsInfSup b.flip) ∧
    ∀ (α β : ℝ), 0 < α → 0 < β →
      (∀ v : LinearMap.ker b.toLinearMap, α * ‖v‖ ≤ ‖kernelForm a b v‖) →
      IsNondegenerate (kernelForm a b) → (∀ p : Q, β * ‖p‖ ≤ ‖b.flip p‖) →
      ∀ (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ),
        ∃ u p, IsSolution a b f g u p ∧
          ‖u‖ ≤ α⁻¹ * ‖f‖ + β⁻¹ * (1 + ‖a‖ / α) * ‖g‖ ∧
          ‖p‖ ≤ β⁻¹ * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖
    := by
  refine ⟨⟨fun hW => ?_, ?_⟩, fun α β hα hβ ha hnd hb f g =>
    exists_solution_estimates a b hα hβ ha hnd hb f g⟩
  · obtain ⟨C, hC, hCb⟩ := exists_norm_le_of_wellPosed a b hW
    have hbf : ∀ p : Q, C⁻¹ * ‖p‖ ≤ ‖b.flip p‖ := fun p => by
      have h := (hCb 0 p).2
      rw [map_zero, map_zero, zero_add, norm_zero, max_eq_left (norm_nonneg _)] at h
      rw [inv_mul_le_iff₀ hC]
      exact h
    have : CompleteSpace (LinearMap.ker b.toLinearMap) :=
      (ContinuousLinearMap.isClosed_ker b).completeSpace_coe
    refine ⟨⟨C⁻¹, inv_pos.mpr hC, fun v => ?_⟩, fun y hy => ?_, ⟨C⁻¹, inv_pos.mpr hC, hbf⟩⟩
    · obtain ⟨G, hG, hGn⟩ :=
        exists_extension_norm_eq (LinearMap.ker b.toLinearMap) (kernelForm a b v)
      have hGv : ∀ w : V, b w = 0 → (G - a v) w = 0 := fun w hw => by
        have h : G w = a v w := hG ⟨w, hw⟩
        rw [sub_apply, h, sub_self]
      obtain ⟨p, hp, -⟩ := exists_flip_eq (inv_pos.mpr hC) hbf (G - a v) hGv
      have hv0 : b (v : V) = 0 := v.property
      have hAv : a v + b.flip p = G := by
        ext w
        rw [add_apply, ContinuousLinearMap.flip_apply, hp w,
          sub_apply]
        ring
      have hn := (hCb v p).1
      rw [hAv, hv0, norm_zero, max_eq_left (norm_nonneg _), hGn] at hn
      rw [inv_mul_le_iff₀ hC]
      exact hn
    · obtain ⟨z, hz, -⟩ := hW (innerSL ℝ (y : V)) 0
      have hzK : b z.1 = 0 := by
        ext q
        exact hz.2 q
      have h1 := hz.1 (y : V)
      have hy0 : b (y : V) = 0 := y.property
      have h2 : a z.1 (y : V) = 0 := hy ⟨z.1, hzK⟩
      rw [h2, hy0, zero_apply, zero_add, innerSL_apply_apply] at h1
      exact Subtype.ext (inner_self_eq_zero.mp h1.symm)
  · rintro ⟨⟨α, hα, ha⟩, hnd, ⟨β, hβ, hb⟩⟩ f g
    obtain ⟨u, p, hs, -, -⟩ := exists_solution_estimates a b hα hβ ha hnd hb f g
    exact ⟨(u, p), hs, fun z hz => eq_of_isSolution hα hβ ha hb hz hs⟩

end MathlibExt.Analysis.InnerProductSpace.BabuskaBrezzi
