/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.SmoothDualHKR
public import MathlibExt.LinearAlgebra.TensorPower.Cons
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.LinearAlgebra.Quotient.Basic
import MathlibExt.Data.Fin.CyclicTupleCoordinates
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Localization.Finiteness

/-!
# The form quotient of Hochschild homology

For a commutative algebra `A` over a field `k`, the normalized map from degree-`n` Hochschild
bar homology to Kähler `n`-forms is `A`-linear. In characteristic zero it is surjective.
If `A` is also smooth and the localized modules are `Aₚ`-linearly isomorphic at every maximal
ideal `p`, the normalized dual HKR map is bijective in degree `n`.
-/

@[expose] public noncomputable section

namespace MathlibExt.RingTheory.DualHochschildForms

open scoped TensorProduct

universe u
variable (k A : Type u) [Field k] [CommRing A] [Algebra k A]

/-- Hochschild chains with the coefficient factor carrying the native `A`-module structure. -/
abbrev BarChains (n : ℕ) := A ⊗[k] TensorPower k n A

private abbrev splitBar (n : ℕ) := (TensorPower.consEquiv k A n).symm

/-- The form coordinate in the split presentation of chains is `A`-linear. -/
def barToForms (n : ℕ) : BarChains k A n →ₗ[A] Forms k A n :=
  ((n.factorial : k)⁻¹ • PiTensorProduct.lift (differentialWedge k A n)).liftBaseChange A

private theorem barToForms_split (n : ℕ) (x : TensorPower k (n + 1) A) :
    barToForms k A n (splitBar k A n x) = tensorToForms k A n x := by
  suffices h : ((barToForms k A n).restrictScalars k).comp (splitBar k A n).toLinearMap =
      tensorToForms k A n from LinearMap.congr_fun h x
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro y
  change barToForms k A n (splitBar k A n (PiTensorProduct.tprod k y)) =
    tensorToForms k A n (PiTensorProduct.tprod k y)
  simp only [splitBar, TensorPower.consEquiv_symm_tprod, barToForms, LinearMap.liftBaseChange_tmul,
    LinearMap.smul_apply, PiTensorProduct.lift.tprod, tensorToForms, formGenerator_apply]
  exact smul_comm _ _ _

private theorem split_face (n : ℕ) (x : Fin (n + 1) → A) (b : A) (i : Fin (n + 2)) :
    splitBar k A n (PiTensorProduct.tprod k (TauCeti.hochschildFace i (Fin.cons b x))) =
      b • splitBar k A n (PiTensorProduct.tprod k (TauCeti.hochschildFace i (Fin.cons 1 x))) := by
  induction i using Fin.lastCases with
  | last =>
    simp only [TauCeti.hochschildFace_last]
    simp [splitBar, ← Fin.succ_last, TensorProduct.smul_tmul', mul_comm]
  | cast i =>
    simp only [TauCeti.hochschildFace_castSucc]
    induction i using Fin.cases with
    | zero =>
      simp [splitBar, Fin.contractNth_zero_cons, TensorProduct.smul_tmul']
    | succ i =>
      simp [splitBar, Fin.contractNth_succ_cons, TensorProduct.smul_tmul']

/-- The ordinary bar boundary in coordinates with the leading tensor factor split off. -/
def barBoundary (n : ℕ) : BarChains k A (n + 1) →ₗ[A] BarChains k A n :=
  ((TensorPower.consEquiv k A n).symm.toLinearMap ∘ₗ tensorBoundary k A (n + 1) ∘ₗ
    (TensorPower.consEquiv k A (n + 1)).toLinearMap ∘ₗ TensorProduct.mk k A _ 1).liftBaseChange A

private theorem barBoundary_split (n : ℕ) (x : TensorPower k (n + 2) A) :
    barBoundary k A n (splitBar k A (n + 1) x) = splitBar k A n (tensorBoundary k A (n + 1) x) := by
  suffices h : (barBoundary k A n).restrictScalars k ∘ₗ (splitBar k A (n + 1)).toLinearMap =
      (splitBar k A n).toLinearMap ∘ₗ tensorBoundary k A (n + 1) from LinearMap.congr_fun h x
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro y
  change barBoundary k A n (splitBar k A (n + 1) (PiTensorProduct.tprod k y)) =
    splitBar k A n (tensorBoundary k A (n + 1) (PiTensorProduct.tprod k y))
  rw [TensorPower.consEquiv_symm_tprod]
  simp only [barBoundary, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.mk_apply, TensorPower.consEquiv_tmul, tensorBoundary, PiTensorProduct.lift.tprod,
    TauCeti.hochschildCoboundary_apply, map_sum, map_zsmul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm (y 0), ← split_face, Fin.cons_self_tail]

/-- On a split pure tensor the two endpoint faces multiply the coefficient. -/
theorem barBoundary_tmul {n : ℕ} (a : A) (x : Fin (n + 1) → A) :
    barBoundary k A n (a ⊗ₜ[k] PiTensorProduct.tprod k x) =
      (a * x 0) ⊗ₜ[k] PiTensorProduct.tprod k (Fin.tail x) +
      (∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) • (a ⊗ₜ[k]
        PiTensorProduct.tprod k (Fin.contractNth i.castSucc (· * ·) x))) +
      (-1 : ℤ) ^ (n + 1) • ((a * x (Fin.last n)) ⊗ₜ[k] PiTensorProduct.tprod k (Fin.init x)) := by
  have h := barBoundary_split k A n (PiTensorProduct.tprod k (Fin.cons a x))
  simp only [splitBar, TensorPower.consEquiv_symm_tprod, Fin.cons_zero, Fin.tail_cons] at h
  rw [h, tensorBoundary, PiTensorProduct.lift.tprod,
    TauCeti.hochschildCoboundary_apply_eq_sum_contractNth_add, map_add, map_sum, map_zsmul,
    Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, Fin.contractNth_zero_cons, ← Fin.succ_castSucc,
    Fin.contractNth_succ_cons, ← Fin.succ_last, Fin.cons_succ, Fin.cons_zero, Fin.val_zero,
    Fin.val_succ, pow_zero, one_smul, TensorPower.consEquiv_symm_tprod, Fin.tail_cons,
    mul_comm (x (Fin.last n)) a, Fin.init_def, map_zsmul]

/-- The cycles in degree `n`, including all chains in degree zero. -/
def barCycles : (n : ℕ) → Submodule A (BarChains k A n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (barBoundary k A n)

variable {k A} in
private theorem mem_cycles_split {n : ℕ} {x : TensorPower k (n + 1) A} :
    splitBar k A n x ∈ barCycles k A n ↔ tensorBoundary k A n x = 0 := by
  cases n with
  | zero => simp [barCycles, tensorBoundary]
  | succ n => simp [barCycles, LinearMap.mem_ker, barBoundary_split]

/-- Every boundary lies in the cycles. -/
theorem barBoundary_mem_cycles (n : ℕ) (z : BarChains k A (n + 1)) :
    barBoundary k A n z ∈ barCycles k A n := by
  obtain ⟨x, rfl⟩ := (splitBar k A (n + 1)).surjective z
  rw [barBoundary_split, mem_cycles_split]
  exact tensorBoundary_boundary k A n x

/-- Boundaries as a submodule of the cycles. -/
def boundariesInCycles (n : ℕ) : Submodule A (barCycles k A n) :=
  (LinearMap.range (barBoundary k A n)).comap (barCycles k A n).subtype

/-- The homology of the split-coordinate Hochschild bar boundary, as an `A`-module. -/
abbrev BarHomology (n : ℕ) :=
  @HasQuotient.Quotient (barCycles k A n) (Submodule A (barCycles k A n))
    (@Submodule.hasQuotient A (barCycles k A n) _ _ _) (boundariesInCycles k A n)

/-- The split form coordinate on cycles vanishes on boundaries. -/
theorem boundaries_le_formKernel (n : ℕ) : boundariesInCycles k A n ≤
    LinearMap.ker ((barToForms k A n).domRestrict (barCycles k A n)) := by
  intro z hz
  change ∃ v, barBoundary k A n v = z.val at hz
  obtain ⟨v, hv⟩ := hz
  obtain ⟨x, rfl⟩ := (splitBar k A (n + 1)).surjective v
  change barToForms k A n z.val = 0
  rw [← hv, barBoundary_split, barToForms_split, tensorToForms_boundary]

/-- The `A`-linear map on bar homology induced by the normalized form coordinate. -/
def barHomologyToForms (n : ℕ) : BarHomology k A n →ₗ[A] Forms k A n := by
  let q := Submodule.liftQ (R := A) (M := barCycles k A n) (R₂ := A) (M₂ := Forms k A n)
    (τ₁₂ := RingHom.id A) (boundariesInCycles k A n)
    ((barToForms k A n).domRestrict (barCycles k A n)) (boundaries_le_formKernel k A n)
  exact q

/-- The form quotient on bar homology is onto even without smoothness. -/
theorem barHomologyToForms_surjective [CharZero k] (n : ℕ) :
    Function.Surjective (barHomologyToForms k A n) := by
  intro ω
  obtain ⟨⟨x, hx⟩, hω⟩ := tensorToForms_surjective_on_cycles k A n ω
  refine ⟨Submodule.mkQ (R := A) (M := barCycles k A n) (boundariesInCycles k A n)
    ⟨splitBar k A n x, mem_cycles_split.mpr hx⟩, ?_⟩
  change barToForms k A n (splitBar k A n x) = ω
  exact (barToForms_split k A n x).trans hω

/-- The class of a cycle in the coefficient-linear bar presentation. -/
def barClass (n : ℕ) : barCycles k A n →ₗ[A] BarHomology k A n := by
  let q := Submodule.mkQ (R := A) (M := barCycles k A n) (boundariesInCycles k A n)
  exact q

variable {k A} in
private theorem barClass_eq_zero {n : ℕ} {z : barCycles k A n} :
    barClass k A n z = 0 ↔ z ∈ boundariesInCycles k A n := by
  have h := Submodule.Quotient.mk_eq_zero (R := A) (M := barCycles k A n) (x := z)
    (boundariesInCycles k A n)
  exact h

private theorem barHomologyToForms_class {n : ℕ} (z : barCycles k A n) :
    barHomologyToForms k A n (barClass k A n z) = barToForms k A n z.val := rfl

private theorem surjective_of_barHomologyToForms_injective (n : ℕ)
    (hi : Function.Injective (barHomologyToForms k A n)) :
    Function.Surjective (hkrOnCohomology k A n (hkrCochain_mem_cocycles k A n)) := by
  apply hkrOnCohomology_surjective_iff.mpr
  intro x hx
  let z : barCycles k A n := ⟨splitBar k A n x, mem_cycles_split.mpr hx.2⟩
  have h₀ : barHomologyToForms k A n (barClass k A n z) = 0 :=
    (barHomologyToForms_class k A z).trans ((barToForms_split k A n x).trans hx.1)
  have hz : barClass k A n z = 0 := hi (h₀.trans (map_zero (barHomologyToForms k A n)).symm)
  have hmem := barClass_eq_zero.mp hz
  change ∃ v, barBoundary k A n v = splitBar k A n x at hmem
  obtain ⟨v, hv⟩ := hmem
  obtain ⟨w, rfl⟩ := (splitBar k A (n + 1)).surjective v
  rw [barBoundary_split] at hv
  exact ⟨w, (splitBar k A n).injective hv⟩

/-- Abstract local isomorphisms suffice: a surjection onto a finite module that embeds its
source is injective by the Orzech property. No compatibility with the form map is needed. -/
theorem hkrOnCohomology_bijective_of_local_equiv [CharZero k] [Algebra.Smooth k A] (n : ℕ)
    (h : ∀ (p : Ideal A) [p.IsMaximal], Nonempty
      (LocalizedModule p.primeCompl (BarHomology k A n) ≃ₗ[Localization.AtPrime p]
        LocalizedModule p.primeCompl (Forms k A n))) :
    Function.Bijective (hkrOnCohomology k A n (hkrCochain_mem_cocycles k A n)) := by
  refine ⟨hkrOnCohomology_injective k A n, surjective_of_barHomologyToForms_injective k A n ?_⟩
  apply injective_of_localized_maximal
  intro p hp
  obtain ⟨e⟩ := h p
  exact OrzechProperty.injective_of_surjective_of_injective e.toLinearMap _ e.injective
    (LocalizedModule.map_surjective p.primeCompl _ (barHomologyToForms_surjective k A n))

end MathlibExt.RingTheory.DualHochschildForms
