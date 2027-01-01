/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.Gamma0StandardCyclicPair
import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassCurveUniformizationMetric

/-!
# Recovering the orbit from the standard cyclic pair

The marked subgroup constrains the matrix of the particular homothety inducing the given
isomorphism; a change of basis for the unmarked lattices alone need not preserve the marking.
-/

open UpperHalfPlane Matrix
open scoped MatrixGroups Manifold ContDiff Pointwise

namespace UpperHalfPlane

local notation "P[" τ "]" => PeriodPair.ofTau ((τ : ℍ) : ℂ)
  (Eq.mpr (congrArg (fun x : ℝ ↦ x ≠ 0) (UpperHalfPlane.coe_im τ)) (UpperHalfPlane.im_ne_zero τ))
local notation "A[" τ "]" => ℂ ⧸ PeriodPair.lattice (P[τ])
local notation "C[" N ", " τ "]" =>
  AddSubgroup.zmultiples (Submodule.Quotient.mk (1 / ((N : ℕ) : ℂ)) : A[τ])

-- Injectivity on the quotient identifies the full inverse image of the target lattice.
private lemma lift_pair_iso {τ τ' : ℍ} (e : A[τ] ≃+ A[τ'])
    (he : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e) :
    ∃ α : ℂ, α ≠ 0 ∧ ((P[τ']).lattice : Set ℂ) = α • ((P[τ]).lattice : Set ℂ) ∧
      ∀ z : ℂ, e (Submodule.Quotient.mk z) = Submodule.Quotient.mk (α * z) := by
  obtain ⟨α, hmap, hlift⟩ := PeriodPair.exists_eq_mulAddMap_zero (he.mdifferentiable (by simp))
    e.map_zero
  have hmk (z : ℂ) : e (Submodule.Quotient.mk z) = Submodule.Quotient.mk (α * z) := by
    simpa only [PeriodPair.mulAddMap_mk, add_zero] using congrFun hlift (Submodule.Quotient.mk z)
  have hmem (z : ℂ) : α * z ∈ (P[τ']).lattice ↔ z ∈ (P[τ]).lattice := by
    rw [← Submodule.Quotient.mk_eq_zero, ← hmk, e.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
  have hα : α ≠ 0 := by
    rintro rfl
    exact (P[τ]).ω₁_div_two_notMem_lattice ((hmem _).mp (by simp))
  refine ⟨α, hα, Set.ext fun z ↦ ?_, hmk⟩
  rw [Set.mem_smul_set]
  have hzdiv : α * (z / α) = z := by rw [mul_comm, div_mul_cancel₀ _ hα]
  refine ⟨fun hz ↦ ⟨z / α, (hmem _).mp (by rwa [hzdiv]), hzdiv⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  exact hmap w hw

-- The covolume gives the signed determinant for this particular lift, even at elliptic points.
private lemma matrix_of_lift {τ τ' : ℍ} {α : ℂ} (hα : α ≠ 0)
    (hL : ((P[τ']).lattice : Set ℂ) = α • ((P[τ]).lattice : Set ℂ)) :
    ∃ δ : SL(2, ℤ), τ = δ • τ' ∧ α = denom δ τ' := by
  have hmap {z : ℂ} (hz : z ∈ (P[τ]).lattice) : α * z ∈ (P[τ']).lattice :=
    show α * z ∈ ((P[τ']).lattice : Set ℂ) from hL ▸ Set.smul_mem_smul_set hz
  obtain ⟨d, c, hden⟩ := PeriodPair.mem_lattice_ofTau.mp (hmap (P[τ]).ω₁_mem_lattice)
  obtain ⟨b, a, hnum⟩ := PeriodPair.mem_lattice_ofTau.mp (hmap (P[τ]).ω₂_mem_lattice)
  change α * 1 = d + c * (τ' : ℂ) at hden
  rw [mul_one] at hden
  change α * (τ : ℂ) = b + a * (τ' : ℂ) at hnum
  have harea := PeriodPair.covolume_eq_of_lattice_eq_smul hα hL
  rw [PeriodPair.covolume_ofTau_upperHalfPlane, PeriodPair.covolume_ofTau_upperHalfPlane] at harea
  have him : ((starRingEnd ℂ α) * (α * (τ : ℂ))).im = τ'.im := by
    rw [← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_ofReal_mul]
    exact harea.symm
  rw [hnum, hden] at him
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.intCast_re, Complex.intCast_im, coe_re, coe_im, zero_mul, zero_add,
    add_zero, sub_zero] at him
  have hdet : a * d - b * c = 1 := by
    have heq : ((a : ℝ) * d - b * c) * τ'.im = 1 * τ'.im := by linear_combination him
    exact_mod_cast mul_right_cancel₀ τ'.im_ne_zero heq
  let δ : SL(2, ℤ) := ⟨!![a, b; c, d], by rwa [Matrix.det_fin_two_of]⟩
  have hδ : α = denom δ τ' := by
    rw [ModularGroup.denom_apply]
    exact hden.trans (add_comm ..)
  refine ⟨δ, UpperHalfPlane.ext ?_, hδ⟩
  rw [coe_specialLinearGroup_apply]
  change (τ : ℂ) = ((↑(a : ℝ) : ℂ) * τ' + ↑(b : ℝ)) / (↑(c : ℝ) * τ' + ↑(d : ℝ))
  push_cast
  rw [add_comm ((c : ℂ) * τ'), ← hden, eq_div_iff hα, mul_comm]
  exact hnum.trans (add_comm ..)

-- Membership of the image of the marked generator detects the lower-left entry.
private lemma gamma0_of_marked_generator {N : ℕ} (hN : 0 < N) {τ' : ℍ} (δ : SL(2, ℤ))
    (hgen : (Submodule.Quotient.mk (denom δ τ' * (1 / (N : ℂ))) : A[τ']) ∈ C[N, τ']) :
    δ ∈ CongruenceSubgroup.Gamma0 N := by
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hgen
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, PeriodPair.mem_lattice_ofTau] at hm
  obtain ⟨s, t, hst⟩ := hm
  rw [ModularGroup.denom_apply, zsmul_eq_mul] at hst
  have hN₀ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp at hst
  have hcoord : ((δ 1 0 + N * t : ℤ) : ℂ) * τ' + ((δ 1 1 + N * s - m : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination -hst
  have hc := (BinaryQuadraticForm.int_eq_zero_of_mul_add_eq_zero τ'.im_ne_zero hcoord).1
  exact CongruenceSubgroup.Gamma0_mem.mpr <| (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    ⟨-t, by linear_combination hc⟩

/-- **Isomorphic standard cyclic pairs lie in the same $\Gamma_0(N)$-orbit.** For $N\ge 1$ and
$\tau,\tau'$ in the upper half-plane, let $A_\tau=\mathbb C/(\mathbb Z+\mathbb Z\tau)$ and let
$C_\tau$ be generated by the class of $1/N$. If a complex Lie group isomorphism from $A_\tau$
to $A_{\tau'}$ carries $C_\tau$ onto $C_{\tau'}$, then $\tau'=\gamma\tau$ for some
$\gamma\in\Gamma_0(N)$.

Source: [H. Darmon, *Rational Points on Modular Elliptic Curves* (§2.5, (2.15) and the following
sentence, p. 18)][darmon2004rationalpoints]. -/
public theorem exists_gamma0_of_standard_cyclic_pair_iso {N : ℕ} (hN : 0 < N) {τ τ' : ℍ}
    (hiso : ∃ e : A[τ] ≃+ A[τ'], (C[N, τ]).map e.toAddMonoidHom = C[N, τ'] ∧
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e.symm) :
    ∃ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 N ∧ τ' = γ • τ := by
  obtain ⟨e, hC, he, -⟩ := hiso
  obtain ⟨α, hα, hL, hmk⟩ := lift_pair_iso e he
  obtain ⟨δ, hδ, rfl⟩ := matrix_of_lift hα hL
  have hgen : (Submodule.Quotient.mk (denom δ τ' * (1 / (N : ℂ))) : A[τ']) ∈ C[N, τ'] := by
    rw [← hmk, ← hC]
    exact ⟨_, AddSubgroup.mem_zmultiples _, rfl⟩
  exact ⟨δ⁻¹, (CongruenceSubgroup.Gamma0 N).inv_mem (gamma0_of_marked_generator hN δ hgen),
    by rw [hδ, inv_smul_smul]⟩

end UpperHalfPlane
