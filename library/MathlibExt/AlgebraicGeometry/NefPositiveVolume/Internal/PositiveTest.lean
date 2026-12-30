/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticCurrents
public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.CurrentInequality
public import Mathlib.GroupTheory.Perm.Finite

/-!
# Positive test forms are nonnegative against nonnegative forms of type (1,1)

For `n > 0`, every `IsPositiveTest` form of degree `2n - 2` has nonnegative wedge product with every
nonnegative (1,1)-form (`isWedgeNonneg_of_positiveTest`); the proof uses its nonnegativity on
complex frames.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals AnalyticCurrents
open Complex Set Matrix Equiv
open scoped Manifold ContDiff Topology

variable {n : ℕ}

private theorem wedgeVal_two_delta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
    (a₁ a₂ : E → ℝ)
    (b : E [⋀^Fin q]→L[ℝ] ℝ) (v : Fin (2 + q) → E) (B : (Fin 2 → E) → ℝ)
    (hB : ∀ w, B w = a₁ (w 0) * a₂ (w 1) - a₁ (w 1) * a₂ (w 0)) (σ₀ : Perm (Fin (2 + q)))
    (h1 : ∀ i, a₁ (v i) = if i = σ₀ (Fin.castAdd q 0) then 1 else 0)
    (h2 : ∀ i, a₂ (v i) = if i = σ₀ (Fin.castAdd q 1) then 1 else 0) :
    wedgeVal 2 q B b v = ((Perm.sign σ₀ : ℤ) : ℝ) * b (fun i ↦ v (σ₀ (Fin.natAdd 2 i))) := by
  let F : E → (Fin 1 → E) → ℝ := fun u w ↦ a₁ u * a₂ (w 0)
  have hF : B = altSum 1 F := by
    funext w
    rw [hB, altSum, Fin.sum_univ_two]
    simp [F, sub_eq_add_neg]
  have e1 := wedgeVal_altSum_left 1 q F b v
  rw [hF]
  refine e1.trans ?_
  let ι : Perm (Fin q) → Perm (Fin (2 + q)) := fun ρ ↦
    σ₀ * finSumFinEquiv.permCongr (Perm.sumCongr 1 ρ)
  have hι0 : ∀ ρ (i : Fin 2), ι ρ (Fin.castAdd q i) = σ₀ (Fin.castAdd q i) := fun ρ i ↦ by
    simp [ι, Equiv.permCongr_apply]
  have hι1 : ∀ ρ (i : Fin q), ι ρ (Fin.natAdd 2 i) = σ₀ (Fin.natAdd 2 (ρ i)) := fun ρ i ↦ by
    simp [ι, Equiv.permCongr_apply]
  have hιs : ∀ ρ, Perm.sign (ι ρ) = Perm.sign σ₀ * Perm.sign ρ := fun ρ ↦ by
    simp [ι, Perm.sign_permCongr, Perm.sign_sumCongr]
  have hιi : Function.Injective ι := by
    intro ρ ρ' h
    ext i
    have h3 : σ₀ (Fin.natAdd 2 (ρ i)) = σ₀ (Fin.natAdd 2 (ρ' i)) := by
      rw [← hι1, ← hι1, h]
    have h4 := σ₀.injective h3
    simpa using congrArg Fin.val h4
  let g : Perm (Fin (2 + q)) → ℝ := fun σ ↦ ((Perm.sign σ : ℤ) : ℝ) *
    F (v (σ (Fin.castAdd q 0))) (fun j ↦ v (σ (Fin.castAdd q j.succ))) *
      b (fun i ↦ v (σ (Fin.natAdd 2 i)))
  have hsum : ∑ _ρ : Perm (Fin q), ((Perm.sign σ₀ : ℤ) : ℝ) *
      b (fun i ↦ v (σ₀ (Fin.natAdd 2 i))) = ∑ σ, g σ := by
    refine Fintype.sum_of_injective ι hιi _ _ (fun σ hσ ↦ ?_) (fun ρ ↦ ?_)
    · have h3 : F (v (σ (Fin.castAdd q 0))) (fun j ↦ v (σ (Fin.castAdd q j.succ))) = 0 := by
        by_contra h4
        apply hσ
        have h5 : a₁ (v (σ (Fin.castAdd q 0))) ≠ 0 := left_ne_zero_of_mul h4
        have h6 : a₂ (v (σ (Fin.castAdd q 1))) ≠ 0 := right_ne_zero_of_mul h4
        rw [h1] at h5
        rw [h2] at h6
        have h7 : σ (Fin.castAdd q 0) = σ₀ (Fin.castAdd q 0) := by
          by_contra h8; exact h5 (ite_eq_right h8)
        have h8 : σ (Fin.castAdd q 1) = σ₀ (Fin.castAdd q 1) := by
          by_contra h9; exact h6 (ite_eq_right h9)
        set τ : Perm (Fin 2 ⊕ Fin q) := finSumFinEquiv.symm.permCongr (σ₀⁻¹ * σ) with hτ
        have h9 : ∀ i : Fin 2, τ (Sum.inl i) = Sum.inl i := by
          intro i
          have h10 : σ (Fin.castAdd q i) = σ₀ (Fin.castAdd q i) := by
            fin_cases i
            · exact h7
            · exact h8
          simp [hτ, Equiv.permCongr_apply, h10]
        obtain ⟨⟨s, ρ⟩, hsρ⟩ := Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl (σ := τ) (by
          rintro _ ⟨i, rfl⟩; exact ⟨i, (h9 i).symm⟩)
        have h11 : s = 1 := by
          ext i
          have := h9 i
          rw [← hsρ] at this
          simp at this
          simp [this]
        refine ⟨ρ, ?_⟩
        have h12 : σ₀⁻¹ * σ = finSumFinEquiv.permCongr (Perm.sumCongr 1 ρ) := by
          rw [← h11]
          have h13 : Perm.sumCongr s ρ = τ := hsρ
          rw [h13, hτ]
          ext x; simp [Equiv.permCongr_apply]
        change σ₀ * _ = σ
        rw [← h12, mul_inv_cancel_left]
      simp only [g]; rw [h3, mul_zero, zero_mul]
    · simp only [g, F]
      have h3 : (fun i ↦ v (ι ρ (Fin.natAdd 2 i))) =
          (fun i ↦ v (σ₀ (Fin.natAdd 2 i))) ∘ ρ := by
        funext i; simp only [Function.comp]; rw [hι1]
      have h4 : b ((fun i ↦ v (σ₀ (Fin.natAdd 2 i))) ∘ ρ) =
          Perm.sign ρ • b (fun i ↦ v (σ₀ (Fin.natAdd 2 i))) :=
        b.toAlternatingMap.map_perm _ ρ
      have h5 : ι ρ (Fin.castAdd q (Fin.succ 0)) = σ₀ (Fin.castAdd q 1) := hι0 ρ 1
      rw [h3, h4, hιs, hι0, h5, h1, h2, ite_eq_left rfl, ite_eq_left rfl]
      rcases Int.units_eq_one_or (Perm.sign ρ) with h | h <;> rw [h] <;> simp
  have h3 : ((Nat.factorial 1 : ℕ) : ℝ) * (q.factorial : ℝ) = q.factorial := by simp
  rw [h3]
  change (q.factorial : ℝ)⁻¹ * ∑ σ, g σ = _
  rw [← hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

-- The rank one form in the direction of a coordinate.
private def coordRankOne (j : Fin n) (w : Fin 2 → En n) : ℝ :=
  (w 0 j).re * (w 1 j).im - (w 1 j).re * (w 0 j).im

private theorem wedgeVal_coordRankOne {m : ℕ} (hq : 2 + m * 2 = (m + 1) * 2) (j : Fin (m + 1))
    (b : En (m + 1) [⋀^Fin (m * 2)]→L[ℝ] ℝ) :
    wedgeVal 2 (m * 2) (coordRankOne j) b (topFrame hq) =
      b (complexFrame (m + 1) m fun a ↦ stdVec (j.succAbove a)) := by
  let e : Fin (2 + m * 2) ≃ Fin (m + 1) × Fin 2 := (finCongr hq).trans finProdFinEquiv.symm
  let π : Perm (Fin (m + 1)) := j.cycleRange.symm
  let σ₀ : Perm (Fin (2 + m * 2)) := e.symm.permCongr (Equiv.prodCongrLeft fun _ ↦ π)
  have hσ : ∀ x, e (σ₀ x) = (π (e x).1, (e x).2) := fun x ↦ by
    simp only [σ₀, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rfl
  have hsign : Perm.sign σ₀ = 1 := by
    rw [Perm.sign_permCongr, Perm.sign_prodCongrLeft, Fin.prod_univ_two, Int.units_mul_self]
  have he0 : e (Fin.castAdd (m * 2) 0) = (0, 0) := by
    rw [← Equiv.eq_symm_apply]; rfl
  have he1 : e (Fin.castAdd (m * 2) 1) = (0, 1) := by
    rw [← Equiv.eq_symm_apply]; rfl
  have he2 : ∀ i : Fin (m * 2), e (Fin.natAdd 2 i) =
      ((finProdFinEquiv.symm i).1.succ, (finProdFinEquiv.symm i).2) := fun i ↦ by
    rw [← Equiv.eq_symm_apply]
    apply Fin.ext
    obtain ⟨⟨a, c⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [Equiv.symm_apply_apply]
    simp [e, finProdFinEquiv]
    ring
  have hfr : ∀ x, topFrame hq x =
      EuclideanSpace.single (e x).1 (if (e x).2 = 0 then (1 : ℂ) else I) := fun x ↦ rfl
  have hπ0 : π 0 = j := by simp [π]
  rw [wedgeVal_two_delta (fun u ↦ (u j).re) (fun u ↦ (u j).im) b (topFrame hq) (coordRankOne j)
    (fun w ↦ rfl) σ₀
    (fun x ↦ ?_) (fun x ↦ ?_), hsign]
  · simp only [Units.val_one, Int.cast_one, one_mul]
    congr 1
    funext i
    rw [hfr, hσ, he2, complexFrame]
    simp only [π, Fin.cycleRange_symm_succ]
    by_cases h : (finProdFinEquiv.symm i).2 = 0
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      ext k; simp [stdVec]
  · have h1 : x = σ₀ (Fin.castAdd (m * 2) 0) ↔ (e x).1 = j ∧ (e x).2 = 0 := by
      rw [← e.apply_eq_iff_eq, hσ, he0, hπ0, Prod.ext_iff]
    rw [hfr]
    by_cases h : x = σ₀ (Fin.castAdd (m * 2) 0)
    · rw [ite_eq_left h]
      obtain ⟨h2, h3⟩ := h1.mp h
      rw [h2, h3]; simp
    · rw [ite_eq_right h]
      by_cases h2 : (e x).1 = j
      · have h3 : (e x).2 ≠ 0 := fun h3 ↦ h (h1.mpr ⟨h2, h3⟩)
        rw [ite_eq_right h3, h2]; simp
      · have h3 : j ≠ (e x).1 := fun h3 ↦ h2 h3.symm
        simp [h3]
  · have h1 : x = σ₀ (Fin.castAdd (m * 2) 1) ↔ (e x).1 = j ∧ (e x).2 = 1 := by
      rw [← e.apply_eq_iff_eq, hσ, he1, hπ0, Prod.ext_iff]
    rw [hfr]
    by_cases h : x = σ₀ (Fin.castAdd (m * 2) 1)
    · rw [ite_eq_left h]
      obtain ⟨h2, h3⟩ := h1.mp h
      rw [h2, h3]; simp
    · rw [ite_eq_right h]
      by_cases h2 : (e x).1 = j
      · have h3 : (e x).2 = 0 := by
          have h4 : (e x).2 ≠ 1 := fun h3 ↦ h (h1.mpr ⟨h2, h3⟩)
          omega
        rw [ite_eq_left h3, h2]; simp
      · have h3 : j ≠ (e x).1 := fun h3 ↦ h2 h3.symm
        simp [h3]

private theorem complexFrame_comp {m : ℕ} (L : En n →L[ℂ] En n) (v : Fin m → En n) :
    (fun i ↦ L (complexFrame n m v i)) = complexFrame n m fun a ↦ L (v a) := by
  funext i
  simp only [complexFrame]
  split_ifs
  · rfl
  · rw [map_smul]

private theorem wedgeVal_nonneg_of_frames (R : RealCoordinateMap n) {m : ℕ} (hm : n = m + 1)
    (hq : 2 + m * 2 = n * 2) (b : En n [⋀^Fin (m * 2)]→L[ℝ] ℝ)
    (hb : ∀ v : Fin m → En n, 0 ≤ b (complexFrame n m v)) {B : TwoForm n} (hB : Psd B) :
    0 ≤ wedgeVal 2 (m * 2) B b (topFrame hq) := by
  subst hm
  obtain ⟨U, dd, hU1, hU2, hBU, hdd⟩ := exists_unitary_diagonal hB.1.isHermitian
  have hd0 : ∀ i, 0 ≤ dd i := fun i ↦ by
    rw [hdd]; exact hB.posSemidef.eigenvalues_nonneg i
  set L := linOfMat U with hL
  set L' := linOfMat Uᴴ with hL'
  have hLL : ∀ u, L' (L u) = u := fun u ↦ by
    ext i
    rw [← linMat_mulVec, ← linMat_mulVec, hL, hL', linMat_linOfMat, linMat_linOfMat, mulVec_mulVec,
      hU1,
      one_mulVec]
  set B' := formOfMat (diagonal fun i ↦ (dd i : ℂ)) with hB'
  have hBB : B = pull L B' := by
    refine oneOne_ext hB.1 ((formOfMat_oneOne (isHermitian_diag dd)).pull _) ?_
    rw [formMat_pull _ (formOfMat_oneOne (isHermitian_diag dd)), hL, linMat_linOfMat,
      formMat_formOfMat (isHermitian_diag dd)]
    exact hBU
  set b' := b.compContinuousLinearMap (L'.restrictScalars ℝ) with hb'
  have hbb : (⇑b : (Fin (m * 2) → En (m + 1)) → ℝ) = fun w ↦ b' (fun i ↦ L (w i)) := by
    funext w
    rw [hb', ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1; funext i; exact (hLL (w i)).symm
  have hB2 : (⇑B : (Fin 2 → En (m + 1)) → ℝ) = fun w ↦ B' (fun i ↦ L (w i)) := by
    funext w
    conv_lhs => rw [hBB]
    rfl
  have e1 : wedgeVal 2 (m * 2) B b (topFrame hq) =
      Complex.normSq (linMat L).det * wedgeVal 2 (m * 2) B' b' (topFrame hq) := by
    have h1 := top_pull R hq (B'.toAlternatingMap.wedgeFin b'.toAlternatingMap) L
    rw [wedgeFin_eq_wedgeVal, wedgeFin_eq_wedgeVal] at h1
    rw [hB2, hbb]
    exact h1
  rw [e1]
  refine mul_nonneg (Complex.normSq_nonneg _) ?_
  have hB3 : (⇑B' : (Fin 2 → En (m + 1)) → ℝ) = fun w ↦ ∑ j, dd j * coordRankOne j w := by
    funext w
    have h1 : w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
    rw [h1, hB', formOfMat_apply (isHermitian_diag dd)]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, RCLike.star_def, Complex.im_sum,
      coordRankOne,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Complex.mul_im, Complex.mul_re]
    ring
  have hsum : ∀ s : Finset (Fin (m + 1)),
    wedgeVal 2 (m * 2) (fun w ↦ ∑ j ∈ s, dd j * coordRankOne j w) b' (topFrame hq) =
      ∑ j ∈ s, dd j * wedgeVal 2 (m * 2) (coordRankOne j) b' (topFrame hq) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using wedgeVal_zero_left 2 (m * 2) b' (topFrame hq)
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [wedgeVal_add_left, wedgeVal_smul_left, ih]
  rw [hB3, hsum]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd0 j) ?_
  rw [wedgeVal_coordRankOne hq j b', hb', ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have h2 := hb fun a ↦ L' (stdVec (j.succAbove a))
  rw [← complexFrame_comp L' (fun a ↦ stdVec (j.succAbove a))] at h2
  exact h2

variable {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M]

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
theorem isWedgeNonneg_of_positiveTest (R : RealCoordinateMap n) (hn : 0 < n)
    (hq : 2 + (n * 2 - 2) = n * 2)
    {β : Forms n M (n * 2 - 2)} (hβ : IsPositiveTest n M β) : IsWedgeNonneg hq β := by
  intro x B hB
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hd : n * 2 - 2 = m * 2 := by omega
  have hq' : 2 + m * 2 = n * 2 := by omega
  have key : ∀ (q : ℕ) (hqd : q = m * 2) (hqq : 2 + q = n * 2) (b : En n [⋀^Fin q]→L[ℝ] ℝ),
      (∀ v : Fin m → En n, 0 ≤ b (fun j ↦ complexFrame n m v (Fin.cast hqd j))) →
        0 ≤ wedgeVal 2 q B b (topFrame hqq) := by
    intro q hqd hqq b hb
    subst hqd
    exact wedgeVal_nonneg_of_frames R hm hqq b hb hB
  refine key _ hd hq _ fun v ↦ ?_
  have hm' : n - 1 = m := by omega
  have h1 := hβ.2 x (fun a ↦ v (Fin.cast hm' a))
  refine h1.trans (le_of_eq ?_)
  change β.val _ _ = β.val _ _
  congr 1

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
