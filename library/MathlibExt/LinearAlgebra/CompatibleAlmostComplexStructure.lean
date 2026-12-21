/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import MathlibExt.LinearAlgebra.AlmostComplexStructure
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Compatible and tame almost complex structures on a symplectic vector space

An almost complex structure `J` on a real vector space with a bilinear form `ω` is `ω`-tame when
`ω v (J v) > 0` for every nonzero `v`, and `ω`-compatible when it is moreover an isometry of `ω`.
For an alternating form `ω`, a compatible `J` makes `g_J u v = ω u (J v)` symmetric and positive
definite, and `h_J = g_J - i ω` satisfies the identities of a Hermitian form for the complex
structure `J.complexModule`, linear in its first argument and conjugate-linear in its second.
On a finite-dimensional normed space, the endomorphisms `T` with `ω v (T v) > 0` for every nonzero
`v` form an open set of `V →L[ℝ] V`, so the tame almost complex structures form an open subset
of the almost complex structures in the topology of `End(V)`.

The openness proof restricts the condition to the unit sphere, which is compact, by homogeneity,
and applies the tube lemma to the continuous map `(T, v) ↦ ω v (T v)`. In finite dimension all
norms on `V` are equivalent, so the topology of `V →L[ℝ] V` in the openness statement does not
depend on the norm chosen.

The theorem keeps the nondegeneracy of `ω`, part of the setting of a symplectic vector space, as
the hypothesis `_hω'`; its proof does not use it.

## Main definitions

* `AlmostComplexStructure.IsTame`, `AlmostComplexStructure.IsCompatible`: the two conditions.

## Main results

* `AlmostComplexStructure.isCompatible_inner_hermitian_isOpen_isTame`: the inner product `g_J`,
  the Hermitian form `h_J` and the openness of the tame structures.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001; revised January 2006 version, Section 12.2 (Definition 12.2).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, Section 2.5.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace AlmostComplexStructure

section Definitions

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

-- `J` is `ω`-tame: `ω v (J v) > 0` for every nonzero `v` (the taming condition). The
-- docstring of `IsCompatible` states both notions.
@[nolint docBlame]
def IsTame (ω : LinearMap.BilinForm ℝ V) (J : AlmostComplexStructure V) : Prop :=
  ∀ v, v ≠ 0 → 0 < ω v (J v)

/-- **Compatible and tame almost complex structures.** Let $\omega$ be a real bilinear form on a
real vector space $V$, and let $J$ be an almost complex structure on $V$: a real-linear map
$J : V \to V$ with $J^2 = -\mathrm{id}_V$. Then $J$ is $\omega$-tame if $\omega(v, Jv) > 0$ for
every nonzero $v \in V$, and $J$ is $\omega$-compatible if it is $\omega$-tame and preserves
$\omega$, that is, $\omega(Ju, Jv) = \omega(u, v)$ for all $u, v \in V$.

Source: introduced here, for Definition 12.2 of A. Cannas da Silva, *Lectures on Symplectic
Geometry* (the version read: the revised January 2006 version, posted by the author), which is
stated there for complex structures on a symplectic vector space $(V, \Omega)$: $J$ is compatible
when $\Omega(u, Jv)$ is a positive inner product, equivalently when
$\Omega(Ju, Jv) = \Omega(u, v)$ for all $u, v$ and $\Omega(u, Ju) > 0$ for all $u \ne 0$, the
taming condition. -/
def IsCompatible (ω : LinearMap.BilinForm ℝ V) (J : AlmostComplexStructure V) : Prop :=
  J.IsTame ω ∧ ∀ u v, ω (J u) (J v) = ω u v

end Definitions

section Properties

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The inner product and Hermitian form of a compatible complex structure, and openness of the
tame ones.** Let $(V, \omega)$ be a finite-dimensional real symplectic vector space: $\omega$ is a
nondegenerate alternating real bilinear form on $V$. Equip $V$ with a norm, and the space
$\mathrm{End}(V)$ of linear endomorphisms of $V$ with the operator norm. Then:

1. for every $\omega$-compatible almost complex structure $J$, the form
   $g_J(u, v) = \omega(u, Jv)$ is symmetric and positive definite, and the complex-valued form
   $h_J(u, v) = g_J(u, v) - i\,\omega(u, v)$ is additive in each argument and satisfies
   $h_J(z u, v) = z\,h_J(u, v)$, $h_J(u, z v) = \bar z\,h_J(u, v)$ and
   $h_J(v, u) = \overline{h_J(u, v)}$ for every $z \in \mathbb{C}$, where
   $(a + b i) v = a v + b\,Jv$ is the complex structure that $J$ induces, while $h_J(v, v)$ is a
   positive real number for every nonzero $v$;
2. the endomorphisms $T$ of $V$ with $\omega(v, Tv) > 0$ for every nonzero $v$ form an open subset
   of $\mathrm{End}(V)$; an almost complex structure is $\omega$-tame exactly when it lies in that
   subset, and the $\omega$-tame almost complex structures form an open subset of the almost
   complex structures in the topology of $\mathrm{End}(V)$.

The nondegeneracy of $\omega$, part of the setting, is not used in the proof.

Source: derived here, for Definition 12.2 of A. Cannas da Silva, *Lectures on Symplectic
Geometry* (the version read: the revised January 2006 version, posted by the author), which is
stated there for complex structures on a symplectic vector space, as the condition that
$\Omega(u, Jv)$ be a positive inner product. -/
public theorem isCompatible_inner_hermitian_isOpen_isTame {ω : LinearMap.BilinForm ℝ V}
    (hω : ω.IsAlt) (_hω' : ω.Nondegenerate) :
    (∀ J : AlmostComplexStructure V, J.IsCompatible ω →
      (∀ u v, ω u (J v) = ω v (J u)) ∧ (∀ v, v ≠ 0 → 0 < ω v (J v)) ∧
      let h : V → V → ℂ := fun u v => (ω u (J v) : ℂ) - Complex.I * (ω u v : ℂ)
      (∀ u u' v, h (u + u') v = h u v + h u' v) ∧ (∀ u v v', h u (v + v') = h u v + h u v') ∧
      (∀ (z : ℂ) u v, h (letI := J.complexModule; z • u) v = z * h u v) ∧
      (∀ (z : ℂ) u v, h u (letI := J.complexModule; z • v) = (starRingEnd ℂ) z * h u v) ∧
      (∀ u v, h v u = (starRingEnd ℂ) (h u v)) ∧
      ∀ v, v ≠ 0 → (h v v).im = 0 ∧ 0 < (h v v).re) ∧
    IsOpen {T : V →L[ℝ] V | ∀ v, v ≠ 0 → 0 < ω v (T v)} ∧
    ∀ J : AlmostComplexStructure V, J.IsTame ω ↔
      LinearMap.toContinuousLinearMap J.toLinearMap ∈
        {T : V →L[ℝ] V | ∀ v, v ≠ 0 → 0 < ω v (T v)} := by
  refine ⟨fun J hJ => ?_, ?_, fun J => ?_⟩
  · obtain ⟨htame, hpres⟩ := hJ
    have hJl : ∀ u v, ω (J u) v = -ω u (J v) := fun u v => by
      have h1 := hpres u (J v)
      rw [J.apply_apply, map_neg] at h1
      linarith
    have hsymm : ∀ u v, ω u (J v) = ω v (J u) := fun u v => by
      rw [← hω.neg_eq (J u) v, hJl, neg_neg]
    have hskew : ∀ u v, ω v u = -ω u v := fun u v => (hω.neg_eq u v).symm
    refine ⟨hsymm, htame, ?_⟩
    intro h
    refine ⟨fun u u' v => ?_, fun u v v' => ?_, fun z u v => ?_, fun z u v => ?_,
      fun u v => ?_, fun v hv => ?_⟩
    · simp only [h, map_add, LinearMap.add_apply]
      push_cast
      ring
    · simp only [h, map_add]
      push_cast
      ring
    · rw [J.complexModule_smul]
      simp only [h, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hpres, hJl]
      apply Complex.ext <;> simp
      ring
    · rw [J.complexModule_smul]
      simp only [h, map_add, map_smul, smul_eq_mul, J.apply_apply, map_neg]
      apply Complex.ext <;> simp <;> ring
    · simp only [h]
      rw [hsymm v u, hskew u v]
      apply Complex.ext <;> simp
    · simp only [h, hω.self_eq_zero]
      refine ⟨by simp, by simpa using htame v hv⟩
  · -- The tame endomorphisms form an open set.
    have hsphere : ∀ {v : V}, v ∈ sphere (0 : V) 1 → v ≠ 0 := by
      intro v hv h0
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hv
      exact zero_ne_one hv
    have hUeq : {T : V →L[ℝ] V | ∀ v, v ≠ 0 → 0 < ω v (T v)} =
        {T : V →L[ℝ] V | ∀ v ∈ sphere (0 : V) 1, 0 < ω v (T v)} := by
      ext T
      refine ⟨fun hT v hv => hT v (hsphere hv), fun hT v hv => ?_⟩
      have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hw : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have hscale : ω v (T v) = ‖v‖ ^ 2 * ω (‖v‖⁻¹ • v) (T (‖v‖⁻¹ • v)) := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        field_simp
      rw [hscale]
      exact mul_pos (by positivity) (hT _ hw)
    let ωc : V →L[ℝ] V →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ ω)
    have hf : Continuous fun p : (V →L[ℝ] V) × V => ω p.2 (p.1 p.2) := by
      have hc : Continuous fun p : (V →L[ℝ] V) × V => ωc p.2 (p.1 p.2) :=
        (ωc.continuous.comp continuous_snd).clm_apply (continuous_fst.clm_apply continuous_snd)
      simpa [ωc] using hc
    rw [hUeq, isOpen_iff_eventually]
    intro T₀ hT₀
    exact (isCompact_sphere (0 : V) 1).eventually_forall_of_forall_eventually fun v hv =>
      hf.continuousAt.eventually (lt_mem_nhds (hT₀ v hv))
  · simp only [IsTame, mem_ofPred_eq, LinearMap.coe_toContinuousLinearMap', coe_toLinearMap]

end Properties

end AlmostComplexStructure
