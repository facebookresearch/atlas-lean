/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.DualHochschildForms
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dual.Lemmas
import MathlibExt.RingTheory.Kaehler.DeRham
import MathlibExt.RingTheory.Kaehler.HochschildPresentation
import MathlibExt.Data.Fin.CyclicTupleCoordinates

/-!
# The normalized dual HKR map on cohomology

For a commutative algebra `A` over a field `k`, the normalized cochain of a functional on Kähler
`n`-forms is a cocycle. If `k` has characteristic zero, the induced map to `HHⁿ(A, A*)` is
injective in every degree.

Over any field, the induced map is surjective in degree `n` if and only if every bar `n`-cycle
sent to zero by the normalized map to forms is a boundary. In degrees zero and one the map is
always surjective. None of these results requires smoothness.

## References

* [G. Hochschild, B. Kostant and A. Rosenberg, *Differential forms on regular affine algebras*
  (pp. 383–408)][hochschild1962differential] (not read; unverified).
* [J.-L. Loday, *Cyclic Homology* (§3.4)][Loday1998Cyclic] (not read; unverified).
-/

@[expose] public noncomputable section

namespace MathlibExt.RingTheory.DualHochschildForms

universe u

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A]

private theorem differentialWedge_contractNth {n : ℕ} (x : Fin (n + 1) → A) (i : Fin n) :
    differentialWedge k A n (Fin.contractNth i.castSucc (· * ·) x) =
      x i.castSucc • differentialWedge k A n (i.castSucc.removeNth x) +
      x i.succ • differentialWedge k A n (i.succ.removeNth x) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    let d := KaehlerDifferential.D k A
    let w := (exteriorPower.ιMulti (M := KaehlerDifferential k A) A (m + 1)).toMultilinearMap
    let y := i.succ.removeNth x
    change w (d ∘ Fin.contractNth i.castSucc (· * ·) x) =
      x i.castSucc • w (d ∘ i.castSucc.removeNth x) + x i.succ • w (d ∘ y)
    have hy : y i = x i.castSucc := by simp [y, Fin.removeNth, Fin.succAbove_succ_self]
    have hleft : Function.update y i (x i.succ) = i.castSucc.removeNth x :=
      Fin.update_removeNth_succ_eq_removeNth_castSucc i x
    rw [Fin.contractNth_castSucc_eq_update_removeNth_succ]
    change w (d ∘ Function.update y i _) = _
    rw [Function.comp_update, Derivation.leibniz, w.map_update_add, w.map_update_smul,
      w.map_update_smul, ← Function.comp_update, hleft, ← hy, ← Function.comp_update,
      Function.update_eq_self]
    rfl

private theorem cancel_adjacent {M : Type*} [AddCommGroup M] {n : ℕ} (v : Fin (n + 1) → M) :
    v 0 + (∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) • (v i.castSucc + v i.succ)) +
      (-1 : ℤ) ^ (n + 1) • v (Fin.last n) = 0 := by
  let f (j : Fin (n + 1)) := (-1 : ℤ) ^ j.val • v j
  have h : (∑ i : Fin n, f i.castSucc) + f (Fin.last n) = f 0 + ∑ i : Fin n, f i.succ :=
    (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  have hsplit (i : Fin n) : (-1 : ℤ) ^ (i.val + 1) • (v i.castSucc + v i.succ) =
      f i.succ - f i.castSucc := by
    rw [smul_add, sub_eq_add_neg, add_comm]
    simp [f, pow_succ]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hlast : (-1 : ℤ) ^ (n + 1) • v (Fin.last n) = -f (Fin.last n) := by simp [f, pow_succ]
  rw [hlast, show v 0 = f 0 by simp [f]]
  rw [← add_sub_assoc, ← h]
  abel

private theorem hkrCochain_cons {n : ℕ} (ψ : Forms k A n →ₗ[k] k) (a : A) (x : Fin n → A) :
    hkrCochain k A n ψ (Fin.cons a x) =
      (n.factorial : k)⁻¹ * ψ (a • differentialWedge k A n x) := by
  rw [hkrCochain_apply]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

/-- The Leibniz rule makes the normalized dual form cochain a Hochschild cocycle. -/
theorem hkrCochain_mem_cocycles (n : ℕ) (ψ : Forms k A n →ₗ[k] k) :
    hkrCochain k A n ψ ∈ TauCeti.hochschildCocycles k A k n := by
  rw [TauCeti.mem_hochschildCocycles_iff]
  apply MultilinearMap.ext
  intro a
  let b := a 0
  let x := Fin.tail a
  let v (i : Fin (n + 1)) := (n.factorial : k)⁻¹ *
    ψ ((b * x i) • differentialWedge k A n (i.removeNth x))
  have hinter (i : Fin n) : hkrCochain k A n ψ
      (Fin.contractNth i.succ.castSucc (· * ·) (Fin.cons b x)) = v i.castSucc + v i.succ := by
    rw [← Fin.succ_castSucc, Fin.contractNth_succ_cons, hkrCochain_cons,
      differentialWedge_contractNth, smul_add, smul_smul, smul_smul, map_add, mul_add]
  rw [← Fin.cons_self_tail a, TauCeti.hochschildCoboundary_apply_eq_sum_contractNth_add,
    Fin.sum_univ_succ]
  change _ = (0 : k)
  change _ + (∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) • hkrCochain k A n ψ
    (Fin.contractNth i.succ.castSucc (· * ·) (Fin.cons b x))) + _ = 0
  simp_rw [hinter]
  simpa only [Fin.castSucc_zero, Fin.contractNth_zero_cons, hkrCochain_cons, Fin.cons_zero,
    Fin.cons_succ, ← Fin.succ_last, Fin.val_zero, pow_zero, one_smul, v, Fin.removeNth_zero,
    Fin.removeNth_last, mul_comm (x (Fin.last n)) b, b, x, Fin.init_def] using
    (cancel_adjacent v)

private def signedSum {n : ℕ} (x : Fin n → A) (f : (Fin n → A) → k) :=
  ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • f (x ∘ σ)

omit [CommRing A] [Algebra k A] in
private theorem signedSum_comp {n : ℕ} (x : Fin n → A) (f : (Fin n → A) → k)
    (ρ : Equiv.Perm (Fin n)) : signedSum k A x (fun y ↦ f (y ∘ ρ)) =
      Equiv.Perm.sign ρ • signedSum k A x f := by
  simp only [signedSum, Finset.smul_sum]
  rw [← Equiv.sum_comp (Equiv.mulRight ρ) (fun σ : Equiv.Perm (Fin n) ↦
    Equiv.Perm.sign ρ • Equiv.Perm.sign σ • f (x ∘ σ))]
  apply Finset.sum_congr rfl
  intro σ _
  change Equiv.Perm.sign σ • f (x ∘ (σ * ρ : Equiv.Perm (Fin n))) =
    Equiv.Perm.sign ρ • Equiv.Perm.sign (σ * ρ) • f (x ∘ (σ * ρ : Equiv.Perm (Fin n)))
  rw [map_mul, smul_smul, mul_left_comm, Int.units_mul_self, mul_one]

private theorem contract_swap {n : ℕ} (y : Fin (n + 1) → A) (i : Fin n) :
    Fin.contractNth i.castSucc (· * ·) (y ∘ Equiv.swap i.castSucc i.succ) =
      Fin.contractNth i.castSucc (· * ·) y := by
  funext j
  rcases lt_trichotomy j i with h | rfl | h
  · have h₁ : j.castSucc ≠ i.castSucc := (Fin.castSucc_lt_castSucc_iff.mpr h).ne
    have h₂ : j.castSucc ≠ i.succ := (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr h)
      Fin.castSucc_lt_succ).ne
    simp [Fin.contractNth, Fin.lt_def.mp h, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  · simp [Fin.contractNth, mul_comm]
  · have h₁ : j.succ ≠ i.castSucc :=
      (lt_trans Fin.castSucc_lt_succ (Fin.succ_lt_succ_iff.mpr h)).ne'
    have h₂ : j.succ ≠ i.succ := (Fin.succ_lt_succ_iff.mpr h).ne'
    simp [Fin.contractNth, (Fin.lt_def.mp h).not_gt, (Fin.lt_def.mp h).ne',
      Equiv.swap_apply_of_ne_of_ne h₁ h₂]

omit [Algebra k A] in
private theorem signedSum_contract [CharZero k] {n : ℕ} (x : Fin (n + 1) → A)
    (f : (Fin n → A) → k) (i : Fin n) :
    signedSum k A x (fun y ↦ f (Fin.contractNth i.castSucc (· * ·) y)) = 0 := by
  have h := signedSum_comp k A x (fun y ↦ f (Fin.contractNth i.castSucc (· * ·) y))
    (Equiv.swap i.castSucc i.succ)
  simp only [contract_swap, Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne,
    Units.neg_smul, one_smul] at h
  linear_combination h / 2

private def signedEvaluator {n : ℕ} (x : Fin n → A) : ((Fin n → A) → k) →+ k where
  toFun := signedSum k A x
  map_zero' := by simp [signedSum]
  map_add' f g := by simp [signedSum, smul_add, Finset.sum_add_distrib]

omit [Algebra k A] in
private theorem signedSum_endpoints {n : ℕ} (x : Fin (n + 1) → A) (b : A)
    (g : (Fin (n + 1) → A) → k) :
    signedSum k A x (fun y ↦ g (Fin.cons (b * y 0) (Fin.tail y))) +
      (-1 : ℤ) ^ (n + 1) • signedSum k A x
        (fun y ↦ g (Fin.cons (y (Fin.last n) * b) (Fin.init y))) = 0 := by
  let lastFace (y : Fin (n + 1) → A) := g (Fin.cons (y (Fin.last n) * b) (Fin.init y))
  have h (y : Fin (n + 1) → A) : lastFace (y ∘ finRotate (n + 1)) =
      g (Fin.cons (b * y 0) (Fin.tail y)) := by
    simp [lastFace, Function.comp, Fin.init_def, Fin.tail_def, mul_comm,
      show ∀ i : Fin n, finRotate (n + 1) i.castSucc = i.succ from
        fun i ↦ finRotate_of_lt i.isLt]
  rw [← funext h, signedSum_comp, sign_finRotate]
  change ((((-1 : ℤˣ) ^ (n + 1 - 1) : ℤˣ) : ℤ) • signedSum k A x lastFace) +
    (-1 : ℤ) ^ (n + 1) • signedSum k A x lastFace = 0
  simp [pow_succ]

private theorem signedSum_coboundary [CharZero k] {n : ℕ} (x : Fin (n + 1) → A) (b : A)
    (g : MultilinearMap (RingHom.id k) (fun _ : Fin (n + 1) ↦ A) k) :
    signedSum k A x (fun y ↦ TauCeti.hochschildCoboundary k A k n g (Fin.cons b y)) = 0 := by
  let f₀ (y : Fin (n + 1) → A) := g (Fin.cons (b * y 0) (Fin.tail y))
  let f₁ (y : Fin (n + 1) → A) := g (Fin.cons (y (Fin.last n) * b) (Fin.init y))
  let m (i : Fin n) (y : Fin (n + 1) → A) := g (Fin.cons b (Fin.contractNth i.castSucc (· * ·) y))
  have expand : (fun y ↦ TauCeti.hochschildCoboundary k A k n g (Fin.cons b y)) =
      f₀ + (∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) • m i) + (-1 : ℤ) ^ (n + 1) • f₁ := by
    funext y
    rw [TauCeti.hochschildCoboundary_apply_eq_sum_contractNth_add, Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, Fin.contractNth_zero_cons, ← Fin.succ_castSucc,
      Fin.contractNth_succ_cons, ← Fin.succ_last, Fin.cons_succ, Fin.cons_zero, Fin.val_zero,
      Fin.val_succ, pow_zero, one_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      f₀, f₁, m, Fin.init_def]
  rw [expand]
  change signedEvaluator k A x (f₀ + (∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) • m i) +
    (-1 : ℤ) ^ (n + 1) • f₁) = 0
  rw [map_add, map_add, map_sum, map_zsmul]
  have hm (i : Fin n) : signedEvaluator k A x (m i) = 0 :=
    signedSum_contract k A x (fun z ↦ g (Fin.cons b z)) i
  simp only [map_zsmul, hm, smul_zero, Finset.sum_const_zero, add_zero]
  exact signedSum_endpoints k A x b g

private theorem signedSum_hkr [CharZero k] {n : ℕ} (x : Fin n → A) (b : A)
    (ψ : Forms k A n →ₗ[k] k) :
    signedSum k A x (fun y ↦ hkrCochain k A n ψ (Fin.cons b y)) =
      ψ (b • differentialWedge k A n x) := by
  let w := exteriorPower.ιMulti (M := KaehlerDifferential k A) A n
  let dx := KaehlerDifferential.D k A ∘ x
  have hterm (σ : Equiv.Perm (Fin n)) : Equiv.Perm.sign σ •
      hkrCochain k A n ψ (Fin.cons b (x ∘ σ)) =
      (n.factorial : k)⁻¹ * ψ (b • differentialWedge k A n x) := by
    rw [hkrCochain_cons]
    change Equiv.Perm.sign σ • ((n.factorial : k)⁻¹ * ψ (b • w (dx ∘ σ))) =
      (n.factorial : k)⁻¹ * ψ (b • w dx)
    rw [w.map_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  simp only [signedSum, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-- Antisymmetrizing a cocycle on its last `n` inputs detects every native form generator. -/
theorem hkrOnCohomology_injective [CharZero k] (n : ℕ) :
    Function.Injective (hkrOnCohomology k A n (hkrCochain_mem_cocycles k A n)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ψ hψ
  rw [hkrOnCohomology_apply, TauCeti.hochschildCohomology.mk_eq_zero_iff] at hψ
  apply LinearMap.toAddMonoidHom_injective
  apply KaehlerDifferential.addMonoidHom_ext_ιMulti
  intro b x
  change ψ (b • differentialWedge k A n x) = 0
  rw [← signedSum_hkr]
  cases n with
  | zero =>
    have hz : hkrCochain k A 0 ψ = 0 := by
      simpa only [TauCeti.hochschildCoboundaries_zero, Submodule.mem_bot] using hψ
    simp [signedSum, hz]
  | succ n =>
    obtain ⟨g, hg⟩ := TauCeti.mem_hochschildCoboundaries_succ_iff.mp hψ
    change TauCeti.hochschildCoboundary k A k n g = hkrCochain k A (n + 1) ψ at hg
    rw [← hg]
    exact signedSum_coboundary k A x b g

open scoped TensorProduct

/-- The Hochschild boundary on tensors, with the zero boundary below degree zero. -/
noncomputable def tensorBoundary : (n : ℕ) →
    (⨂[k] (_ : Fin (n + 1)), A) →ₗ[k] (⨂[k] (_ : Fin n), A)
  | 0 => 0
  | n + 1 => PiTensorProduct.lift (TauCeti.hochschildCoboundary k A _ n (PiTensorProduct.tprod k))

/-- The chain-to-forms comparison, normalized so that its dual is the stipulated cochain. -/
noncomputable def tensorToForms (n : ℕ) : (⨂[k] (_ : Fin (n + 1)), A) →ₗ[k] Forms k A n :=
  (n.factorial : k)⁻¹ • PiTensorProduct.lift (formGenerator k A n)

private theorem lift_hkrCochain (n : ℕ) (ψ : Forms k A n →ₗ[k] k) :
    PiTensorProduct.lift (hkrCochain k A n ψ) = (tensorToForms k A n).dualMap ψ := by
  symm
  apply PiTensorProduct.lift.unique
  intro x
  simp [tensorToForms, LinearMap.dualMap_apply, hkrCochain_apply]

private theorem lift_coboundary {n : ℕ} (g : MultilinearMap (RingHom.id k)
    (fun _ : Fin (n + 1) ↦ A) k) : PiTensorProduct.lift (TauCeti.hochschildCoboundary k A k n g) =
      (tensorBoundary k A (n + 1)).dualMap (PiTensorProduct.lift g) := by
  symm
  apply PiTensorProduct.lift.unique
  intro x
  simp [tensorBoundary, LinearMap.dualMap_apply, TauCeti.hochschildCoboundary_apply]

section Criterion

variable {k A}

private theorem mem_cocycles_iff_lift {n : ℕ} {g : MultilinearMap (RingHom.id k)
    (fun _ : Fin (n + 1) ↦ A) k} : g ∈ TauCeti.hochschildCocycles k A k n ↔
      PiTensorProduct.lift g ∈ LinearMap.ker (tensorBoundary k A (n + 1)).dualMap := by
  rw [TauCeti.mem_hochschildCocycles_iff, LinearMap.mem_ker, ← lift_coboundary]
  simp

private theorem mem_boundaries_iff_lift {n : ℕ} {g : MultilinearMap (RingHom.id k)
    (fun _ : Fin (n + 1) ↦ A) k} : g ∈ TauCeti.hochschildCoboundaries k A k n ↔
      PiTensorProduct.lift g ∈ LinearMap.range (tensorBoundary k A n).dualMap := by
  cases n with
  | zero =>
    have hz : (tensorBoundary k A 0).dualMap = 0 := by ext; simp [tensorBoundary]
    rw [hz]
    simp
  | succ n =>
    rw [TauCeti.mem_hochschildCoboundaries_succ_iff, LinearMap.mem_range]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨PiTensorProduct.lift f, (lift_coboundary k A f).symm⟩
    · rintro ⟨f, hf⟩
      obtain ⟨v, rfl⟩ := PiTensorProduct.lift.surjective f
      exact ⟨v, PiTensorProduct.lift.injective ((lift_coboundary k A v).trans hf)⟩

private theorem surjective_iff_representatives {n : ℕ} :
    Function.Surjective (hkrOnCohomology k A n (hkrCochain_mem_cocycles k A n)) ↔
      ∀ g ∈ TauCeti.hochschildCocycles k A k n, ∃ ψ,
        g - hkrCochain k A n ψ ∈ TauCeti.hochschildCoboundaries k A k n := by
  constructor
  · intro hs g hg
    obtain ⟨ψ, hψ⟩ := hs (TauCeti.hochschildCohomology.mk k A k n ⟨g, hg⟩)
    exact ⟨ψ, (TauCeti.hochschildCohomology.mk_eq_mk_iff k A k n _ _).mp hψ.symm⟩
  · intro h z
    obtain ⟨g, rfl⟩ := TauCeti.hochschildCohomology.mk_surjective k A k n z
    obtain ⟨ψ, hψ⟩ := h g g.property
    exact ⟨ψ, ((TauCeti.hochschildCohomology.mk_eq_mk_iff k A k n g
      ⟨_, hkrCochain_mem_cocycles k A n ψ⟩).mpr hψ).symm⟩

/-- Surjectivity is equivalent to exactness on bar cycles with zero form coordinate. -/
theorem hkrOnCohomology_surjective_iff {n : ℕ} :
    Function.Surjective (hkrOnCohomology k A n (hkrCochain_mem_cocycles k A n)) ↔
      LinearMap.ker (tensorToForms k A n) ⊓ LinearMap.ker (tensorBoundary k A n) ≤
        LinearMap.range (tensorBoundary k A (n + 1)) := by
  rw [surjective_iff_representatives, ← Subspace.dualAnnihilator_le_dualAnnihilator_iff,
    Subspace.dualAnnihilator_inf_eq, ← LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    ← LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    ← LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  constructor
  · intro h s hs
    obtain ⟨g, rfl⟩ := PiTensorProduct.lift.surjective s
    obtain ⟨ψ, hψ⟩ := h g (mem_cocycles_iff_lift.mpr hs)
    rw [mem_boundaries_iff_lift, map_sub, lift_hkrCochain] at hψ
    exact Submodule.mem_sup.mpr ⟨_, ⟨ψ, rfl⟩, _, hψ, add_sub_cancel _ _⟩
  · intro h g hg
    obtain ⟨_, ⟨ψ, rfl⟩, f, hf, he⟩ :=
      Submodule.mem_sup.mp (h (mem_cocycles_iff_lift.mp hg))
    refine ⟨ψ, mem_boundaries_iff_lift.mpr ?_⟩
    rwa [map_sub, lift_hkrCochain, ← he, add_sub_cancel_left]

end Criterion

/-- Antisymmetrization implies that the normalized form map is already onto on bar cycles. -/
theorem tensorToForms_surjective_on_cycles [CharZero k] (n : ℕ) :
    Function.Surjective
      ((tensorToForms k A n).domRestrict (LinearMap.ker (tensorBoundary k A n))) := by
  let F := (tensorToForms k A n).domRestrict (LinearMap.ker (tensorBoundary k A n))
  change Function.Surjective F
  rw [← LinearMap.range_eq_top]
  by_contra h
  obtain ⟨ψ, hψ, hz⟩ := F.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
  apply hψ
  apply hkrOnCohomology_injective k A n
  rw [map_zero, hkrOnCohomology_apply, TauCeti.hochschildCohomology.mk_eq_zero_iff]
  change hkrCochain k A n ψ ∈ TauCeti.hochschildCoboundaries k A k n
  rw [mem_boundaries_iff_lift, lift_hkrCochain, LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    Submodule.mem_dualAnnihilator]
  intro x hx
  exact hz (F.mem_range_self ⟨x, hx⟩)

/-- The form coordinate annihilates every bar boundary. -/
theorem tensorToForms_boundary (n : ℕ) (x) :
    tensorToForms k A n (tensorBoundary k A (n + 1) x) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro ψ
  have h := mem_cocycles_iff_lift.mp (hkrCochain_mem_cocycles k A n ψ)
  rw [LinearMap.mem_ker, lift_hkrCochain] at h
  exact LinearMap.congr_fun h x

/-- Two successive tensor boundaries compose to zero. -/
theorem tensorBoundary_boundary (n : ℕ) (x) :
    tensorBoundary k A n (tensorBoundary k A (n + 1) x) = 0 := by
  cases n with
  | zero => simp [tensorBoundary]
  | succ n =>
    apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro ψ
    obtain ⟨g, rfl⟩ := PiTensorProduct.lift.surjective ψ
    have hb := TauCeti.mem_hochschildCoboundaries_succ_iff.mpr
      (⟨g, rfl⟩ : ∃ v, TauCeti.hochschildCoboundary k A k n v =
        TauCeti.hochschildCoboundary k A k n g)
    have h := mem_cocycles_iff_lift.mp
      (TauCeti.hochschildCoboundaries_le_hochschildCocycles k A k (n + 1) hb)
    rw [LinearMap.mem_ker, lift_coboundary] at h
    exact LinearMap.congr_fun h x

/-- In degree zero every functional on the commutative algebra is a trace. -/
theorem hkrOnCohomology_surjective_zero :
    Function.Surjective (hkrOnCohomology k A 0 (hkrCochain_mem_cocycles k A 0)) := by
  apply surjective_iff_representatives.mpr
  intro g _
  let e := exteriorPower.zeroEquiv A (KaehlerDifferential k A)
  let f := (MultilinearMap.ofSubsingleton (RingHom.id k) A k (0 : Fin 1)).symm g
  let ψ := f ∘ₗ (e.restrictScalars k).toLinearMap
  have h : hkrCochain k A 0 ψ = g := by
    ext a
    rw [hkrCochain_apply]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, ψ, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply, e, map_smul,
      exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
    change g (fun _ ↦ a 0) = g a
    exact congrArg g (funext fun i ↦ congrArg a (Subsingleton.elim (α := Fin 1) 0 i))
  exact ⟨ψ, h ▸ by simp⟩

private noncomputable def pairFunctional (g : MultilinearMap (RingHom.id k) (fun _ : Fin 2 ↦ A) k) :
    A ⊗[k] A →ₗ[k] k :=
  TensorProduct.lift (((MultilinearMap.ofSubsingletonₗ k (RingHom.id k) A k (0 : Fin 1)).symm :
    _ ≃ₗ[k] _).toLinearMap.comp g.curryLeft)

private theorem pairFunctional_tmul (g : MultilinearMap (RingHom.id k) (fun _ : Fin 2 ↦ A) k)
    (a b : A) : pairFunctional k A g (a ⊗ₜ[k] b) = g ![a, b] := by
  change g (Fin.cons a (fun _ ↦ b)) = g ![a, b]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem pairFunctional_boundary {g : MultilinearMap (RingHom.id k) (fun _ : Fin 2 ↦ A) k}
    (hg : g ∈ TauCeti.hochschildCocycles k A k 1) : (pairFunctional k A g).comp
      ((KaehlerDifferential.Hochschild.boundaryTwo k A).restrictScalars k) = 0 := by
  apply TensorProduct.ext'
  intro a y
  induction y using TensorProduct.inductionOn with
  | tmul b c =>
    change pairFunctional k A g (KaehlerDifferential.Hochschild.boundaryTwo k A
      (a ⊗ₜ[k] (b ⊗ₜ[k] c))) = 0
    rw [KaehlerDifferential.Hochschild.boundaryTwo_tmul, map_add, map_sub]
    simp only [pairFunctional_tmul]
    have h := DFunLike.congr_fun (TauCeti.mem_hochschildCocycles_iff.mp hg) ![a, b, c]
    change TauCeti.hochschildCoboundary k A k 1 g ![a, b, c] = 0 at h
    rw [TauCeti.hochschildCoboundary_one_apply] at h
    exact h
  | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]

/-- In degree one the presentation of Kähler differentials gives all Hochschild cocycles. -/
theorem hkrOnCohomology_surjective_one :
    Function.Surjective (hkrOnCohomology k A 1 (hkrCochain_mem_cocycles k A 1)) := by
  apply surjective_iff_representatives.mpr
  intro g hg
  let η := (KaehlerDifferential.D k A).tensorProductTo.restrictScalars k
  have hf : pairFunctional k A g ∈ LinearMap.range η.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro z hz
    obtain ⟨y, rfl⟩ := (KaehlerDifferential.Hochschild.boundaryTwo_exact k A z).mp hz
    exact LinearMap.congr_fun (pairFunctional_boundary k A hg) y
  obtain ⟨f, he⟩ := hf
  let e := exteriorPower.oneEquiv A (KaehlerDifferential k A)
  let ψ := f.comp (e.restrictScalars k).toLinearMap
  have h : hkrCochain k A 1 ψ = g := by
    ext a
    rw [hkrCochain_apply]
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, ψ, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply, e, map_smul,
      exteriorPower.oneEquiv_ιMulti]
    have hv := LinearMap.congr_fun he (a 0 ⊗ₜ[k] a 1)
    rw [pairFunctional_tmul] at hv
    change f (a 0 • KaehlerDifferential.D k A (a 1)) = _ at hv
    refine hv.trans (congrArg g ?_)
    funext i
    fin_cases i <;> rfl
  exact ⟨ψ, h ▸ by simp⟩

end MathlibExt.RingTheory.DualHochschildForms
