/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ConfoundedGLM

/-!
# Tests for the identification of direct effects

A sequence of models with dense loadings `Γ_p = (1, …, 1)ᵀ`, latent variance `Σ_w = 1`, sparse
direct effects `B_p = e₀` and `τ_p = max p 1` satisfies the hypotheses of Proposition 1
(`λ_1(Γ_p Γ_pᵀ) = p`, unit diagonal, `‖B_p‖₁ ≤ 1`), so `B_p - P_Γp^⊥ B_p → 0`. A second sequence
with the same loadings and the same confounded coefficient but direct effects `B_p + 1_p / p` and
projection coefficient `-1 / p` satisfies them too: the two direct effects differ for every
`p ≥ 1`, and `directEffect_asymptotically_identified` forces their difference to `0`.
-/

@[expose] public section

open Matrix Filter Asymptotics Topology
open MathlibExt.Probability.Statistics.LinearModel

namespace DomainsTest.Biology.Omics.ConfoundedGLMIdentification

open Domains.Biology.Omics.ConfoundedGLM

/-! ### The hypotheses of Proposition 1 are satisfiable -/

/-- Dense loadings `Γ_p = (1, …, 1)ᵀ`. -/
def Γs (p : ℕ) : Matrix (Fin p) (Fin 1) ℝ := of fun _ _ => 1

/-- Latent variance `Σ_w = 1`. -/
def Sws (_ : ℕ) : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- The sparse direct effect `B_p = e₀`. -/
def Bs (p : ℕ) : Matrix (Fin p) (Fin 1) ℝ := of fun j _ => if (j : ℕ) = 0 then 1 else 0

/-- The spike sequence `τ_p = max p 1`. -/
noncomputable def τs (p : ℕ) : ℝ := max (p : ℝ) 1

theorem spiked_Γs (p : ℕ) : Γs p * Sws p * (Γs p)ᵀ = of fun _ _ => 1 := by
  ext i j
  simp [Γs, Sws, Matrix.mul_apply]

theorem spike_Γs : ∀ᶠ p in atTop,
    τs p ≤ sortedEigenvalue (Γs p * Sws p * (Γs p)ᵀ) 1 := by
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hS : (Γs p * Sws p * (Γs p)ᵀ).IsHermitian := by
    have h := isHermitian_mul_mul_conjTranspose (Γs p) (isHermitian_one (n := Fin 1) (α := ℝ))
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hτ : τs p = p := max_eq_left (by exact_mod_cast hp)
  rw [hτ]
  refine le_sortedEigenvalue_one_of_mulVec_eq_smul hS (v := fun _ => 1)
    (fun h => by simpa using congrFun h ⟨0, hp⟩) ?_
  rw [spiked_Γs]
  ext i
  simp [mulVec, dotProduct]

theorem sum_abs_Bs (p : ℕ) : ∑ j, |Bs p j 0| ≤ 1 := by
  cases p with
  | zero => simp
  | succ k => simp [Bs, Fin.sum_univ_succ, Fin.succ_ne_zero]

theorem tendsto_norm_τs : Tendsto (fun p => ‖τs p‖) atTop atTop := by
  refine tendsto_atTop_mono (fun p => ?_) tendsto_natCast_atTop_atTop
  rw [Real.norm_eq_abs, τs, abs_of_pos (lt_max_of_lt_right one_pos)]
  exact le_max_left _ _

/-- A bounded sequence is `o(τ_p)`. -/
theorem isLittleO_τs {f : ℕ → ℝ} (hf : ∀ p, |f p| ≤ 2) : f =o[atTop] τs := by
  refine IsBigO.trans_isLittleO (g := fun _ => (1 : ℝ)) ?_
    ((isLittleO_one_left_iff ℝ).mpr tendsto_norm_τs)
  exact IsBigO.of_bound 2 (Eventually.of_forall fun p => by simpa using hf p)

/-- The hypotheses of `directEffect_identification` hold for this sequence, and its conclusion
`B_p - P_Γ^⊥ B_p → 0` follows. -/
theorem identification_example :
    ∀ ε > 0, ∀ᶠ p in atTop, ∀ j ℓ,
      |Bs p j ℓ - (residualMatrix (Γs p) * Bs p) j ℓ| ≤ ε :=
  (directEffect_identification Γs Sws Bs τs (fun _ => isHermitian_one)
    ⟨1, one_pos, fun p => le_max_right _ _⟩ spike_Γs (M := 1)
    (Eventually.of_forall fun p j => by rw [spiked_Γs]; simp)
    (fun ℓ => isLittleO_τs fun p => by
      obtain rfl : ℓ = 0 := Subsingleton.elim _ _
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      linarith [sum_abs_Bs p])).1


/-! ### Two models with the same moments -/

/-- A second direct effect `B_p = e₀ + 1_p / p`. -/
noncomputable def Bs' (p : ℕ) : Matrix (Fin p) (Fin 1) ℝ := Bs p + of fun _ _ => 1 / (p : ℝ)

/-- Its projection coefficient `D = -1 / p`. -/
noncomputable def Ds' (p : ℕ) : Matrix (Fin 1) (Fin 1) ℝ := of fun _ _ => -1 / (p : ℝ)

theorem same_confounded_coefficient (p : ℕ) :
    Bs p + Γs p * (0 : Matrix (Fin 1) (Fin 1) ℝ) = Bs' p + Γs p * Ds' p := by
  ext j ℓ
  simp [Bs', Ds', Γs, Matrix.mul_apply]
  ring

theorem sum_abs_Bs' (p : ℕ) : ∑ j, |Bs' p j 0| ≤ 2 := by
  have h : ∀ j, |Bs' p j 0| ≤ |Bs p j 0| + 1 / (p : ℝ) := fun j => by
    have e : Bs' p j 0 = Bs p j 0 + 1 / (p : ℝ) := rfl
    rw [e]
    calc |Bs p j 0 + 1 / (p : ℝ)| ≤ |Bs p j 0| + |1 / (p : ℝ)| := abs_add_le _ _
      _ = |Bs p j 0| + 1 / (p : ℝ) := by
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))]
  calc ∑ j, |Bs' p j 0| ≤ ∑ j, (|Bs p j 0| + 1 / (p : ℝ)) := Finset.sum_le_sum fun j _ => h j
    _ = ∑ j, |Bs p j 0| + p * (1 / (p : ℝ)) := by simp [Finset.sum_add_distrib]
    _ ≤ 1 + 1 := by
        gcongr
        · exact sum_abs_Bs p
        · rcases Nat.eq_zero_or_pos p with hp | hp
          · simp [hp]
          · rw [mul_one_div_cancel (by exact_mod_cast hp.ne')]
    _ = 2 := by norm_num

/-- The direct effects differ at every `p ≥ 1` although the residual covariance and the
confounded coefficient agree, and the identification theorem makes the difference vanish. -/
theorem asymptotically_identified_example :
    (∀ p ≥ 1, Bs p ≠ Bs' p) ∧
      ∀ ε > 0, ∀ᶠ p in atTop, ∀ j ℓ, |Bs p j ℓ - Bs' p j ℓ| ≤ ε := by
  refine ⟨fun p hp h => ?_, ?_⟩
  · have := congrFun (congrFun h ⟨0, hp⟩) 0
    simp [Bs'] at this
    omega
  · exact (directEffect_asymptotically_identified Γs Γs Sws Sws Bs Bs' (fun _ => 0) Ds' τs
      (fun _ => isHermitian_one) (fun _ => isHermitian_one) (fun _ => rfl)
      same_confounded_coefficient ⟨1, one_pos, fun p => le_max_right _ _⟩ spike_Γs (M := 1)
      (Eventually.of_forall fun p j => by rw [spiked_Γs]; simp)
      (fun ℓ => isLittleO_τs fun p => by
        obtain rfl : ℓ = 0 := Subsingleton.elim _ _
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
        linarith [sum_abs_Bs p])
      (fun ℓ => isLittleO_τs fun p => by
        obtain rfl : ℓ = 0 := Subsingleton.elim _ _
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
        exact sum_abs_Bs' p)).2

end DomainsTest.Biology.Omics.ConfoundedGLMIdentification
