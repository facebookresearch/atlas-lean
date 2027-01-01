/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic

/-!
# The Leibniz rule for the signed-permutation wedge product

The wedge product written as a normalised signed sum over permutations (`wedgeVal`), the alternating
sum that computes exterior derivatives (`altSum`), and the Leibniz rule which relates them
(`altSum_wedgeVal`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

open Equiv Finset

variable {E : Type*}

-- The wedge product of functions `α` of `p`-tuples and `β` of `q`-tuples, evaluated on a tuple `v`
-- of length `p + q`: the sum over the permutations `σ` of the `p + q` indices of `sign σ` times the
-- value of `α` on the first `p` entries of `v ∘ σ` times the value of `β` on the last `q` entries,
-- divided by `p! * q!`.
def wedgeVal (p q : ℕ) (α : (Fin p → E) → ℝ) (β : (Fin q → E) → ℝ) (v : Fin (p + q) → E) : ℝ :=
  ((p.factorial : ℝ) * q.factorial)⁻¹ *
    ∑ σ : Perm (Fin (p + q)), ((Perm.sign σ : ℤ) : ℝ) *
      α (fun i ↦ v (σ (Fin.castAdd q i))) * β (fun i ↦ v (σ (Fin.natAdd p i)))

-- The alternating sum `∑ i, (-1) ^ i * F (v i) (v without its entry i)` over the entries of a tuple
-- `v` of length `p + 1`. It computes the exterior derivative of a form of degree `p` from its
-- derivative `F`.
def altSum (p : ℕ) (F : E → (Fin p → E) → ℝ) (v : Fin (p + 1) → E) : ℝ :=
  ∑ i : Fin (p + 1), (-1 : ℝ) ^ (i : ℕ) * F (v i) (fun j ↦ v (i.succAbove j))

-- Decomposition of a permutation by the image of zero.
private def permSplit (m : ℕ) : Fin (m + 1) × Perm (Fin m) → Perm (Fin (m + 1)) :=
  fun x ↦ x.1.cycleRange.symm * Perm.decomposeFin.symm (0, x.2)

private theorem permSplit_zero {m : ℕ} (i : Fin (m + 1)) (τ : Perm (Fin m)) :
    permSplit m (i, τ) 0 = i := by
  simp [permSplit]

private theorem permSplit_succ {m : ℕ} (i : Fin (m + 1)) (τ : Perm (Fin m)) (j : Fin m) :
    permSplit m (i, τ) j.succ = i.succAbove (τ j) := by
  simp [permSplit]

private theorem permSplit_sign {m : ℕ} (i : Fin (m + 1)) (τ : Perm (Fin m)) :
    Perm.sign (permSplit m (i, τ)) = (-1) ^ (i : ℕ) * Perm.sign τ := by
  simp [permSplit]

private theorem permSplit_bijective (m : ℕ) : Function.Bijective (permSplit m) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨i, σ⟩ ⟨i', σ'⟩ h
    have h0 : i = i' := by
      have := congrArg (fun f : Perm (Fin (m + 1)) ↦ f 0) h
      simpa only [permSplit_zero] using this
    subst h0
    have : σ = σ' := by
      ext j : 1
      have := congrArg (fun f : Perm (Fin (m + 1)) ↦ f j.succ) h
      simp only [permSplit_succ] at this
      exact Fin.succAbove_right_injective this
    rw [this]
  · simp [Fintype.card_perm, Nat.factorial_succ]

private theorem sum_permSplit {m : ℕ} (f : Perm (Fin (m + 1)) → ℝ) :
    ∑ σ, f σ = ∑ i : Fin (m + 1), ∑ τ : Perm (Fin m), f (permSplit m (i, τ)) := by
  rw [← Fintype.sum_prod_type', ← (permSplit_bijective m).sum_comp f]

theorem wedgeVal_altSum_left (p q : ℕ) (F : E → (Fin p → E) → ℝ) (β : (Fin q → E) → ℝ)
    (v : Fin (p + 1 + q) → E) :
    wedgeVal (p + 1) q (altSum p F) β v =
      ((p.factorial : ℝ) * q.factorial)⁻¹ * ∑ σ : Perm (Fin (p + 1 + q)),
        ((Perm.sign σ : ℤ) : ℝ) * F (v (σ (Fin.castAdd q 0))) (fun j ↦ v (σ (Fin.castAdd q j.succ)))
            * β (fun i ↦ v (σ (Fin.natAdd (p + 1) i))) := by
  set X := ∑ σ : Perm (Fin (p + 1 + q)), ((Perm.sign σ : ℤ) : ℝ) *
        F (v (σ (Fin.castAdd q 0))) (fun j ↦ v (σ (Fin.castAdd q j.succ))) *
        β (fun i ↦ v (σ (Fin.natAdd (p + 1) i))) with hX
  have h : ∑ σ : Perm (Fin (p + 1 + q)), ((Perm.sign σ : ℤ) : ℝ) *
      altSum p F (fun i ↦ v (σ (Fin.castAdd q i))) * β (fun i ↦ v (σ (Fin.natAdd (p + 1) i))) =
      ((p + 1 : ℕ) : ℝ) * X := by
    simp only [altSum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hi : ∀ i : Fin (p + 1), ∑ σ : Perm (Fin (p + 1 + q)), ((Perm.sign σ : ℤ) : ℝ) *
        ((-1 : ℝ) ^ (i : ℕ) * F (v (σ (Fin.castAdd q i)))
          (fun j ↦ v (σ (Fin.castAdd q (i.succAbove j))))) *
          β (fun i ↦ v (σ (Fin.natAdd (p + 1) i))) = X := by
      intro i
      let π : Perm (Fin (p + 1 + q)) :=
        finSumFinEquiv.permCongr (Perm.sumCongr i.cycleRange.symm 1)
      have hπ0 : π (Fin.castAdd q 0) = Fin.castAdd q i := by
        simp [π, Equiv.permCongr_apply]
      have hπs : ∀ j : Fin p, π (Fin.castAdd q j.succ) = Fin.castAdd q (i.succAbove j) := by
        intro j; simp [π, Equiv.permCongr_apply]
      have hπr : ∀ k : Fin q, π (Fin.natAdd (p + 1) k) = Fin.natAdd (p + 1) k := by
        intro k; simp [π, Equiv.permCongr_apply]
      have hsgn : Perm.sign π = (-1) ^ (i : ℕ) := by
        simp [π, Perm.sign_permCongr, Perm.sign_sumCongr]
      symm
      rw [hX, ← Equiv.sum_comp (Equiv.mulRight π)]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Equiv.coe_mulRight, Perm.mul_apply, hπ0, hπs, hπr, map_mul, hsgn]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hi i]
    simp
  rw [wedgeVal, h, Nat.factorial_succ]
  push_cast
  have h1 : (p.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (q.factorial : ℝ) ≠ 0 := by positivity
  have h3 : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem wedgeVal_altSum_right (p q : ℕ) (α : (Fin p → E) → ℝ) (G : E → (Fin q → E) → ℝ)
    (v : Fin (p + (q + 1)) → E) :
    wedgeVal p (q + 1) α (altSum q G) v =
      ((p.factorial : ℝ) * q.factorial)⁻¹ * ∑ σ : Perm (Fin (p + (q + 1))),
        ((Perm.sign σ : ℤ) : ℝ) * α (fun i ↦ v (σ (Fin.castAdd (q + 1) i))) *
          G (v (σ (Fin.natAdd p 0))) (fun j ↦ v (σ (Fin.natAdd p j.succ))) := by
  set X := ∑ σ : Perm (Fin (p + (q + 1))), ((Perm.sign σ : ℤ) : ℝ) *
        α (fun i ↦ v (σ (Fin.castAdd (q + 1) i))) *
        G (v (σ (Fin.natAdd p 0))) (fun j ↦ v (σ (Fin.natAdd p j.succ))) with hX
  have h : ∑ σ : Perm (Fin (p + (q + 1))), ((Perm.sign σ : ℤ) : ℝ) *
      α (fun i ↦ v (σ (Fin.castAdd (q + 1) i))) * altSum q G (fun i ↦ v (σ (Fin.natAdd p i))) =
      ((q + 1 : ℕ) : ℝ) * X := by
    simp only [altSum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hi : ∀ i : Fin (q + 1), ∑ σ : Perm (Fin (p + (q + 1))), ((Perm.sign σ : ℤ) : ℝ) *
        α (fun i ↦ v (σ (Fin.castAdd (q + 1) i))) *
        ((-1 : ℝ) ^ (i : ℕ) * G (v (σ (Fin.natAdd p i)))
          (fun j ↦ v (σ (Fin.natAdd p (i.succAbove j))))) = X := by
      intro i
      let π : Perm (Fin (p + (q + 1))) :=
        finSumFinEquiv.permCongr (Perm.sumCongr 1 i.cycleRange.symm)
      have hπ0 : π (Fin.natAdd p 0) = Fin.natAdd p i := by
        simp [π, Equiv.permCongr_apply]
      have hπs : ∀ j : Fin q, π (Fin.natAdd p j.succ) = Fin.natAdd p (i.succAbove j) := by
        intro j; simp [π, Equiv.permCongr_apply]
      have hπr : ∀ k : Fin p, π (Fin.castAdd (q + 1) k) = Fin.castAdd (q + 1) k := by
        intro k; simp [π, Equiv.permCongr_apply]
      have hsgn : Perm.sign π = (-1) ^ (i : ℕ) := by
        simp [π, Perm.sign_permCongr, Perm.sign_sumCongr]
      symm
      rw [hX, ← Equiv.sum_comp (Equiv.mulRight π)]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Equiv.coe_mulRight, Perm.mul_apply, hπ0, hπs, hπr, map_mul, hsgn]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hi i]
    simp
  rw [wedgeVal, h, Nat.factorial_succ]
  push_cast
  have h1 : (p.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (q.factorial : ℝ) ≠ 0 := by positivity
  have h3 : (q : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem altSum_wedgeVal (p q : ℕ) (α : (Fin p → E) → ℝ) (β : (Fin q → E) → ℝ)
    (F : E → (Fin p → E) → ℝ) (G : E → (Fin q → E) → ℝ) (v : Fin (p + q + 1) → E) :
    altSum (p + q) (fun u w ↦ wedgeVal p q (F u) β w + wedgeVal p q α (G u) w) v =
      wedgeVal (p + 1) q (altSum p F) β (v ∘ Fin.cast (by omega)) +
        (-1) ^ p * wedgeVal p (q + 1) α (altSum q G) v := by
  have hL : altSum (p + q) (fun u w ↦ wedgeVal p q (F u) β w + wedgeVal p q α (G u) w) v =
      ((p.factorial : ℝ) * q.factorial)⁻¹ *
      (∑ σ : Perm (Fin (p + q + 1)), ((Perm.sign σ : ℤ) : ℝ) *
        F (v (σ 0)) (fun j ↦ v (σ (Fin.castAdd q j).succ)) *
          β (fun k ↦ v (σ (Fin.natAdd p k).succ)) +
      ∑ σ : Perm (Fin (p + q + 1)), ((Perm.sign σ : ℤ) : ℝ) *
        α (fun j ↦ v (σ (Fin.castAdd q j).succ)) *
          G (v (σ 0)) (fun k ↦ v (σ (Fin.natAdd p k).succ))) := by
    rw [sum_permSplit, sum_permSplit, ← Finset.sum_add_distrib, Finset.mul_sum, altSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [wedgeVal, permSplit_zero, permSplit_succ, permSplit_sign]
    rw [← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, mul_left_comm,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    push_cast
    ring
  rw [hL, wedgeVal_altSum_left, wedgeVal_altSum_right, mul_add]
  congr 1
  · congr 1
    have hpq : p + q + 1 = p + 1 + q := by omega
    let e : Fin (p + q + 1) ≃ Fin (p + 1 + q) := finCongr hpq
    rw [← Equiv.sum_comp (Equiv.permCongr e)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have e0 : e.symm (Fin.castAdd q 0) = 0 := by
      apply Fin.ext; simp [e]
    have e1 : ∀ j : Fin p, e.symm (Fin.castAdd q j.succ) = (Fin.castAdd q j).succ := by
      intro j; apply Fin.ext; simp [e]
    have e2 : ∀ k : Fin q, e.symm (Fin.natAdd (p + 1) k) = (Fin.natAdd p k).succ := by
      intro k; apply Fin.ext; simp [e]; omega
    have e3 : ∀ x, Fin.cast (by omega : p + 1 + q = p + q + 1) (e x) = x := by
      intro x; apply Fin.ext; simp [e]
    simp only [Function.comp, Equiv.permCongr_apply, e0, e1, e2, e3, Perm.sign_permCongr]
  · rw [mul_left_comm]
    congr 1
    let i : Fin (p + q + 1) := ⟨p, by omega⟩
    have hs : Perm.sign i.cycleRange.symm = (-1) ^ p := by
      simp [i]
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulRight i.cycleRange.symm)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have h0 : i.cycleRange.symm 0 = Fin.natAdd p (0 : Fin (q + 1)) := by
      rw [Fin.cycleRange_symm_zero]; apply Fin.ext; simp [i]
    have h1 : ∀ j : Fin p, i.cycleRange.symm (Fin.castAdd q j).succ = Fin.castAdd (q + 1) j := by
      intro j; rw [Fin.cycleRange_symm_succ, Fin.succAbove_of_castSucc_lt]
      · apply Fin.ext; simp
      · simp [Fin.lt_def, i]
    have h2 : ∀ k : Fin q, i.cycleRange.symm (Fin.natAdd p k).succ = Fin.natAdd p k.succ := by
      intro k; rw [Fin.cycleRange_symm_succ, Fin.succAbove_of_le_castSucc]
      · apply Fin.ext; simp; omega
      · simp [Fin.le_def, i]
    simp only [Equiv.coe_mulRight, Perm.mul_apply, map_mul, hs]
    rw [h0]
    simp only [h1, h2]
    push_cast
    ring

section Pointwise

theorem wedgeVal_add_left (p q : ℕ) (α α' : (Fin p → E) → ℝ) (β : (Fin q → E) → ℝ)
    (v : Fin (p + q) → E) : wedgeVal p q (fun w ↦ α w + α' w) β v =
      wedgeVal p q α β v + wedgeVal p q α' β v := by
  simp only [wedgeVal, mul_add, add_mul, Finset.sum_add_distrib]

theorem wedgeVal_add_right (p q : ℕ) (α : (Fin p → E) → ℝ) (β β' : (Fin q → E) → ℝ)
    (v : Fin (p + q) → E) : wedgeVal p q α (fun w ↦ β w + β' w) v =
      wedgeVal p q α β v + wedgeVal p q α β' v := by
  simp only [wedgeVal, mul_add, Finset.sum_add_distrib]

theorem wedgeVal_smul_left (p q : ℕ) (c : ℝ) (α : (Fin p → E) → ℝ) (β : (Fin q → E) → ℝ)
    (v : Fin (p + q) → E) : wedgeVal p q (fun w ↦ c * α w) β v = c * wedgeVal p q α β v := by
  simp only [wedgeVal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by ring

theorem wedgeVal_smul_right (p q : ℕ) (c : ℝ) (α : (Fin p → E) → ℝ) (β : (Fin q → E) → ℝ)
    (v : Fin (p + q) → E) : wedgeVal p q α (fun w ↦ c * β w) v = c * wedgeVal p q α β v := by
  simp only [wedgeVal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by ring

theorem wedgeVal_zero_left (p q : ℕ) (β : (Fin q → E) → ℝ) (v : Fin (p + q) → E) :
    wedgeVal p q (fun _ ↦ 0) β v = 0 := by simp [wedgeVal]

theorem wedgeVal_zero_right (p q : ℕ) (α : (Fin p → E) → ℝ) (v : Fin (p + q) → E) :
    wedgeVal p q α (fun _ ↦ 0) v = 0 := by simp [wedgeVal]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem wedgeVal_one_left (q : ℕ) (B : E [⋀^Fin q]→L[ℝ] ℝ) (v : Fin (0 + q) → E) :
    wedgeVal 0 q (fun _ ↦ 1) B v = B (fun i ↦ v (Fin.natAdd 0 i)) := by
  let e : Fin q ≃ Fin (0 + q) := finCongr (by omega)
  have he : ∀ i, Fin.natAdd 0 i = e i := by intro i; apply Fin.ext; simp [e]
  have h : ∀ σ : Equiv.Perm (Fin (0 + q)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * 1 * B (fun i ↦ v (σ (Fin.natAdd 0 i))) =
        B (fun i ↦ v (Fin.natAdd 0 i)) := by
    intro σ
    let τ : Equiv.Perm (Fin q) := (Equiv.permCongr e).symm σ
    have h1 : (fun i ↦ v (σ (Fin.natAdd 0 i))) = (fun i ↦ v (Fin.natAdd 0 i)) ∘ τ := by
      funext i; simp [he, τ]
    have h2 := B.toAlternatingMap.map_perm (fun i ↦ v (Fin.natAdd 0 i)) τ
    have h3 : Equiv.Perm.sign τ = Equiv.Perm.sign σ := by
      simp only [τ, Equiv.permCongr_symm]; exact Equiv.Perm.sign_permCongr _ _
    rw [h1]
    have h4 : B ((fun i ↦ v (Fin.natAdd 0 i)) ∘ τ) =
        Equiv.Perm.sign τ • B (fun i ↦ v (Fin.natAdd 0 i)) := h2
    rw [h4, h3, Units.smul_def, zsmul_eq_mul, mul_one, ← mul_assoc, ← Int.cast_mul]
    simp
  rw [wedgeVal, Finset.sum_congr rfl fun σ _ ↦ h σ]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    Nat.factorial_zero, Nat.cast_one, one_mul, zero_add]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem hasFDerivAt_wedgeVal {p q : ℕ} {a : E → E [⋀^Fin p]→L[ℝ] ℝ} {b : E → E [⋀^Fin q]→L[ℝ] ℝ}
    {a' : E →L[ℝ] E [⋀^Fin p]→L[ℝ] ℝ} {b' : E →L[ℝ] E [⋀^Fin q]→L[ℝ] ℝ} {z : E}
    (ha : HasFDerivAt a a' z) (hb : HasFDerivAt b b' z) (w : Fin (p + q) → E) :
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt (fun y ↦ wedgeVal p q (a y) (b y) w) L z ∧
      ∀ u, L u = wedgeVal p q (a' u) (b z) w + wedgeVal p q (a z) (b' u) w := by
  have hsum : HasFDerivAt (fun y ↦ ∑ σ : Equiv.Perm (Fin (p + q)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * a y (fun i ↦ w (σ (Fin.castAdd q i))) *
        b y (fun i ↦ w (σ (Fin.natAdd p i))))
      (∑ σ : Equiv.Perm (Fin (p + q)),
        ((((Equiv.Perm.sign σ : ℤ) : ℝ) * a z (fun i ↦ w (σ (Fin.castAdd q i)))) •
          ((ContinuousAlternatingMap.apply ℝ E ℝ (fun i ↦ w (σ (Fin.natAdd p i)))).comp b') +
        b z (fun i ↦ w (σ (Fin.natAdd p i))) • (((Equiv.Perm.sign σ : ℤ) : ℝ) •
          ((ContinuousAlternatingMap.apply ℝ E ℝ (fun i ↦ w (σ (Fin.castAdd q i)))).comp a'))))
            z := by
    refine HasFDerivAt.fun_sum fun σ _ ↦ ?_
    have h1 : HasFDerivAt (fun y ↦ a y (fun i ↦ w (σ (Fin.castAdd q i))))
        ((ContinuousAlternatingMap.apply ℝ E ℝ (fun i ↦ w (σ (Fin.castAdd q i)))).comp a') z :=
      (ContinuousAlternatingMap.apply ℝ E ℝ (fun i ↦ w (σ (Fin.castAdd q i)))).hasFDerivAt.comp z ha
    have h2 : HasFDerivAt (fun y ↦ b y (fun i ↦ w (σ (Fin.natAdd p i))))
        ((ContinuousAlternatingMap.apply ℝ E ℝ (fun i ↦ w (σ (Fin.natAdd p i)))).comp b') z :=
      (ContinuousAlternatingMap.apply ℝ E ℝ (fun i ↦ w (σ (Fin.natAdd p i)))).hasFDerivAt.comp z hb
    exact (h1.const_mul _).mul h2
  refine ⟨_, hsum.const_mul (((p.factorial : ℝ) * q.factorial)⁻¹), fun u ↦ ?_⟩
  simp only [wedgeVal, smul_apply, sum_apply,
    add_apply, ContinuousLinearMap.comp_apply,
    ContinuousAlternatingMap.apply_apply, smul_eq_mul, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun σ _ ↦ by ring

end Pointwise

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
