/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.LatticeFolding.WitnessNormBounds
import Mathlib.Tactic.NormNum

open Polynomial

namespace Cslib.Crypto.Protocols.LatticeFolding.Test

private lemma ajtaiLift_natCast_j0 (n : ℕ) :
    ajtaiLift (q := 7) (j := 0) (n : AjtaiRing 7 0) =
      AdjoinRoot.mk (X ^ (2 ^ 0) + 1 : ℤ[X]) (C (n : ZMod 7).valMinAbs) := by
  have : Fact (1 < 7) := ⟨by decide⟩
  have hfg : (X ^ (2 ^ 0) + 1 : ℤ[X]).map (Int.castRingHom (ZMod 7)) =
      (X ^ (2 ^ 0) + 1 : (ZMod 7)[X]) := by
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  unfold ajtaiLift
  have h1 : (by
      simpa only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one] using (n : AjtaiRing 7 0) :
      AdjoinRoot ((X ^ (2 ^ 0) + 1 : ℤ[X]).map (Int.castRingHom (ZMod 7)))) =
      AdjoinRoot.mk _ (C (n : ZMod 7)) := by
    have hEq : ∀ {g : (ZMod 7)[X]}
        (h : (X ^ (2 ^ 0) + 1 : ℤ[X]).map (Int.castRingHom (ZMod 7)) = g),
        Eq.mp (congrArg AdjoinRoot h.symm) (n : AdjoinRoot g) =
          AdjoinRoot.mk ((X ^ (2 ^ 0) + 1 : ℤ[X]).map (Int.castRingHom (ZMod 7)))
            (C (n : ZMod 7)) := by
      intro g h
      subst h
      simp
    exact hEq hfg
  rw [h1, AdjoinRoot.centeredLift_mk]
  have hdeg_lt : (C (n : ZMod 7)).degree <
      ((X ^ (2 ^ 0) + 1 : ℤ[X]).map (Int.castRingHom (ZMod 7))).degree := by
    rw [hfg]
    have hdeg1 : (X ^ (2 ^ 0) + 1 : (ZMod 7)[X]).degree = 1 := by
      rw [pow_zero, pow_one]
      exact Polynomial.degree_X_add_C (1 : ZMod 7)
    rw [hdeg1]
    exact (Polynomial.degree_C_le).trans_lt (by decide)
  rw [(Polynomial.modByMonic_eq_self_iff ((ajtaiMonic 0).map _)).mpr hdeg_lt,
    Polynomial.sum_C_index (by simp)]
  simp

private lemma coeffSupNorm_ajtaiLift_natCast_j0 (n : ℕ) (hn : n ≤ 3) :
    AdjoinRoot.coeffSupNorm (ajtaiMonic 0) (ajtaiLift (q := 7) (j := 0) (n : AjtaiRing 7 0)) =
      (n : ℝ) := by
  have hdeg : (X ^ (2 ^ 0) + 1 : ℤ[X]).natDegree = 1 := by simp
  rw [ajtaiLift_natCast_j0, AdjoinRoot.coeffSupNorm_mk]
  have hC_deg : (C ((n : ZMod 7).valMinAbs) : ℤ[X]).degree < (X ^ (2 ^ 0) + 1 : ℤ[X]).degree := by
    rw [Polynomial.degree_eq_natDegree (ajtaiMonic 0).ne_zero, hdeg]
    exact (Polynomial.degree_C_le).trans_lt (by decide)
  rw [(Polynomial.modByMonic_eq_self_iff (ajtaiMonic 0)).mpr hC_deg]
  have hval : (n : ZMod 7).valMinAbs = (n : ℤ) := by
    interval_cases n <;> decide
  rw [hval, Pi.norm_def]
  have hsup : Finset.univ.sup (fun i : Fin (X ^ (2 ^ 0) + 1 : ℤ[X]).natDegree =>
      ‖(C (n : ℤ) : ℤ[X]).coeff i‖₊) = ‖(n : ℤ)‖₊ := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      have hi : (i : ℕ) = 0 := by omega
      simp [hi]
    · exact (Finset.le_sup (f := fun i : Fin (X ^ (2 ^ 0) + 1 : ℤ[X]).natDegree =>
        ‖(C (n : ℤ) : ℤ[X]).coeff i‖₊) (Finset.mem_univ ⟨0, by omega⟩)).trans_eq' (by simp)
  rw [hsup, coe_nnNorm, Int.norm_eq_abs]
  simp

private lemma ajtaiVectorNorm_singleton_natCast_j0 (n : ℕ) (hn : n ≤ 3) :
    ajtaiVectorNorm (q := 7) (j := 0) (m := 1) ![((n : ℕ) : AjtaiRing 7 0)] = (n : ℝ) := by
  unfold ajtaiVectorNorm
  have hsup : (Finset.univ.sup fun i : Fin 1 =>
      (AdjoinRoot.coeffSupNorm (ajtaiMonic 0)
        (ajtaiLift (![((n : ℕ) : AjtaiRing 7 0)] i))).toNNReal) = (n : ℝ).toNNReal := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      simp [coeffSupNorm_ajtaiLift_natCast_j0 n hn]
    · exact (Finset.le_sup (f := fun i : Fin 1 =>
        (AdjoinRoot.coeffSupNorm (ajtaiMonic 0)
          (ajtaiLift (![((n : ℕ) : AjtaiRing 7 0)] i))).toNNReal)
        (Finset.mem_univ (0 : Fin 1))).trans_eq' (by
          simp [coeffSupNorm_ajtaiLift_natCast_j0 n hn])
  rw [hsup, Real.coe_toNNReal _ (Nat.cast_nonneg n)]

private lemma mulCoeffOpNorm_ajtaiLift_zero_or_one (c : AjtaiRing 7 0)
    (hc : c ∈ ({0, 1} : Finset (AjtaiRing 7 0))) :
    AdjoinRoot.mulCoeffOpNorm (ajtaiMonic 0) (ajtaiLift c) ≤ 1 := by
  have hlift0 : ajtaiLift (q := 7) (j := 0) 0 = 0 := by
    have h := ajtaiLift_natCast_j0 0
    simpa using h
  have hlift1 : ajtaiLift (q := 7) (j := 0) 1 = 1 := by
    have h := ajtaiLift_natCast_j0 1
    have hv : (1 : ZMod 7).valMinAbs = 1 := by decide
    simpa [hv] using h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · rw [hlift0, AdjoinRoot.mulCoeffOpNorm_le_iff _ zero_le_one]
    intro b
    rw [zero_mul, one_mul]
    have h0 : AdjoinRoot.coeffSupNorm (ajtaiMonic 0) 0 = 0 := by
      rw [← (AdjoinRoot.mk (X ^ (2 ^ 0) + 1 : ℤ[X])).map_zero, AdjoinRoot.coeffSupNorm_mk]
      simp only [zero_modByMonic, coeff_zero]
      exact norm_zero
    rw [h0]
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective b
    rw [AdjoinRoot.coeffSupNorm_mk]
    exact norm_nonneg _
  · rw [hlift1, AdjoinRoot.mulCoeffOpNorm_le_iff _ zero_le_one]
    intro b
    simp

private lemma isStrongSamplingSet_zero_one :
    IsStrongSamplingSet ({0, 1} : Finset (AjtaiRing 7 0)) := by
  rw [isStrongSamplingSet_iff]
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · simp
  · simp
  · exact (hab rfl).elim

/-- Positive nonzero test for `foldingWitnessNormBounds` on `AjtaiRing 7 0` with `𝒞 = {0, 1}`,
`B = 1`, `γ = 1`, `w₁ = w₂ = ![1]`, `c = 1`, verifying all five clauses including the nontrivial
folded norm `ajtaiVectorNorm (w₁ + c • w₂) = 2 ≤ 2` and strict budgets below `β = 5`. -/
example :
    let w₁ : Fin 1 → AjtaiRing 7 0 := ![1]
    let w₂ : Fin 1 → AjtaiRing 7 0 := ![1]
    let W : ℕ → ℕ → (Fin 1 → AjtaiRing 7 0) := fun k _ => ![(2 ^ k : AjtaiRing 7 0)]
    let wStep : ℕ → Fin 1 → AjtaiRing 7 0 := fun k => ![((k + 1 : ℕ) : AjtaiRing 7 0)]
    ajtaiVectorNorm (w₁ + (1 : AjtaiRing 7 0) • w₂) = 2 ∧
    ajtaiVectorNorm (w₁ + (1 : AjtaiRing 7 0) • w₂) ≤ (1 + 1) * 1 ∧
    ajtaiVectorNorm (W 2 0) ≤ (1 + 1) ^ 2 * 1 ∧
    ajtaiVectorNorm (wStep 2) ≤ (1 + (2 : ℝ) * 1) * 1 ∧
    ajtaiVectorNorm (W 1 0) < 5 ∧
    ajtaiVectorNorm (wStep 1) < 5 := by
  let 𝒞 : Finset (AjtaiRing 7 0) := {0, 1}
  let w₁ : Fin 1 → AjtaiRing 7 0 := ![1]
  let w₂ : Fin 1 → AjtaiRing 7 0 := ![1]
  let W : ℕ → ℕ → (Fin 1 → AjtaiRing 7 0) := fun k _ => ![(2 ^ k : AjtaiRing 7 0)]
  let cLev : ℕ → ℕ → AjtaiRing 7 0 := fun _ _ => 1
  let wStep : ℕ → Fin 1 → AjtaiRing 7 0 := fun k => ![((k + 1 : ℕ) : AjtaiRing 7 0)]
  let v : ℕ → Fin 1 → AjtaiRing 7 0 := fun _ => ![1]
  let cStep : ℕ → AjtaiRing 7 0 := fun _ => 1
  have hw1 : ajtaiVectorNorm w₁ ≤ 1 := by
    have := ajtaiVectorNorm_singleton_natCast_j0 1 (by decide)
    simpa [w₁] using this.le
  have hres := foldingWitnessNormBounds (q := 7) (j := 0) (m := 1) (by decide)
    𝒞 isStrongSamplingSet_zero_one 1 1 zero_le_one zero_le_one
    mulCoeffOpNorm_ajtaiLift_zero_or_one
    w₁ w₂ hw1 hw1 1 (by simp [𝒞])
    W cLev (fun _ => by simpa [W] using hw1) (fun _ _ => by simp [𝒞, cLev])
    (fun i _ => by ext x; fin_cases x; simp [W, cLev, pow_succ, mul_two])
    wStep v cStep (by simpa [wStep] using hw1) (fun _ => hw1) (fun _ => by simp [𝒞, cStep])
    (fun i => by ext x; fin_cases x; simp [wStep, v, cStep])
    5
  have hfold_eq : ajtaiVectorNorm (w₁ + (1 : AjtaiRing 7 0) • w₂) = 2 := by
    have h2 : w₁ + (1 : AjtaiRing 7 0) • w₂ = ![((2 : ℕ) : AjtaiRing 7 0)] := by
      ext x; fin_cases x; simp [w₁, w₂, one_add_one_eq_two]
    rw [h2]
    simpa using ajtaiVectorNorm_singleton_natCast_j0 2 (by decide)
  refine ⟨hfold_eq, hres.1, hres.2.1 2 0, hres.2.2.1 2,
    hres.2.2.2.1 2 (by norm_num) 1 (by decide) 0,
    hres.2.2.2.2 2 (by norm_num) 1 (by decide)⟩

/-- Genuine negative boundary test: dropping only `h𝒞short` (setting `γ = 0` while `c = 1 ∈ 𝒞`
has operator norm `1 > 0`, with all other hypotheses `0 < q`, `IsStrongSamplingSet 𝒞`, `0 ≤ B`,
`0 ≤ γ`, `ajtaiVectorNorm w₁ ≤ B`, `ajtaiVectorNorm w₂ ≤ B`, `c ∈ 𝒞` satisfied), the single-fold
bound `ajtaiVectorNorm (w₁ + c • w₂) ≤ (1 + γ) * B = 1` genuinely fails since the norm is `2`. -/
example :
    ¬ (ajtaiVectorNorm ((![1] : Fin 1 → AjtaiRing 7 0) + (1 : AjtaiRing 7 0) • ![1]) ≤
      (1 + (0 : ℝ)) * 1) := by
  intro h
  have h2 : (![1] : Fin 1 → AjtaiRing 7 0) + (1 : AjtaiRing 7 0) • ![1] =
      ![((2 : ℕ) : AjtaiRing 7 0)] := by
    ext x; fin_cases x; simp [one_add_one_eq_two]
  rw [h2] at h
  have hval : ajtaiVectorNorm (q := 7) (j := 0) (m := 1) ![((2 : ℕ) : AjtaiRing 7 0)] = 2 := by
    simpa using ajtaiVectorNorm_singleton_natCast_j0 2 (by decide)
  rw [hval] at h
  norm_num at h

end Cslib.Crypto.Protocols.LatticeFolding.Test
