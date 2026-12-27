/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.DistortedEquilibrium

/-! # Sector sales from equilibrium expenditure shares -/

@[expose] public section

namespace WantedExt.Economics.DistortedEquilibriumWanted

open scoped BigOperators

-- If final output is degree-one homogeneous and strictly increasing in each nonnegative input,
-- every price in a cost-minimizing bundle with unit final output and unit cost is strictly
-- positive.
private lemma final_price_pos {S : ℕ} {F : (Fin S → ℝ) → ℝ}
    (hFhom : ∀ t : ℝ, 0 < t → ∀ x : Fin S → ℝ, 0 ≤ x → F (t • x) = t * F x)
    (hFstrict : ∀ x : Fin S → ℝ, 0 ≤ x → ∀ j : Fin S,
      StrictMonoOn (fun t : ℝ => F (Function.update x j t)) (Set.Ici 0))
    {P v : Fin S → ℝ} (hv : 0 ≤ v) (hFv : F v = 1) (hPv : P ⬝ᵥ v = 1)
    (hmin : ∀ u : Fin S → ℝ, 0 ≤ u → F u = 1 → 1 ≤ P ⬝ᵥ u) (j : Fin S) :
    0 < P j := by
  by_contra hP
  have hPj : P j ≤ 0 := le_of_not_gt hP
  let u : Fin S → ℝ := Function.update v j (v j + 1)
  have hu : 0 ≤ u := fun k => by
    by_cases hkj : k = j
    · subst hkj
      simp only [u, Function.update_self, Pi.zero_apply]
      have hvk : 0 ≤ v k := hv k
      linarith
    · simp only [u, Function.update_of_ne hkj, Pi.zero_apply]
      exact hv k
  have hFu_gt : 1 < F u := by
    rw [← hFv]
    have hvj : 0 ≤ v j := hv j
    have hmono := hFstrict v hv j (Set.mem_Ici.mpr hvj)
      (Set.mem_Ici.mpr (by linarith)) (lt_add_one (v j))
    dsimp only at hmono
    rwa [Function.update_eq_self] at hmono
  have hFu_pos : 0 < F u := by linarith
  have ht_pos : 0 < (F u)⁻¹ := inv_pos.mpr hFu_pos
  have ht_lt : (F u)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hFu_gt
  have hFtu : F ((F u)⁻¹ • u) = 1 := by
    rw [hFhom (F u)⁻¹ ht_pos u hu, inv_mul_cancel₀ hFu_pos.ne']
  have hge : 1 ≤ P ⬝ᵥ ((F u)⁻¹ • u) := hmin _ (smul_nonneg ht_pos.le hu) hFtu
  rw [dotProduct_smul, smul_eq_mul] at hge
  have hPu : P ⬝ᵥ u = P ⬝ᵥ v + P j := by
    simp only [dotProduct, u]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun k => P k * v k) (Finset.mem_univ j)]
    simp only [Function.update_self]
    have hsum : ∑ k ∈ Finset.univ.erase j, P k * Function.update v j (v j + 1) k =
        ∑ k ∈ Finset.univ.erase j, P k * v k :=
      Finset.sum_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hsum]
    ring
  rw [hPu, hPv] at hge
  have hmul : (F u)⁻¹ * (1 + P j) ≤ (F u)⁻¹ * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
  linarith

/-- Consider a distorted equilibrium with positive labor supply and productivities,
nonnegative input wedges, and no subsidies or public spending. The final and sector
technologies are continuous, concave and homogeneous of degree one on nonnegative bundles,
and continuously differentiable on positive bundles. Final production is strictly increasing
in each input and sector production is nondecreasing, with each sector technology also
differentiable along any positive input coordinate at a boundary bundle.

Use the equilibrium predicate and shares of `distortedEquilibrium`. Sector `i` uses `M_ij`
units of good `j`. Its intermediate share `Ω_ij = P_j M_ij / (P_i Q_i)` values that input at
its market price `P_j`, excluding the wedge. Its labor share is `ω^L_i = W L_i / (P_i Q_i)`.
The final expenditure share is `β_j = P_j Y_j / Y`, where `Y` is gross final output.

Suppose every sector has positive output and `I - Ω` is invertible. Then the row of sales
relative to labor income, `γ_i = P_i Q_i / (W L)`, equals the row `r = βᵀ (I - Ω)⁻¹` divided
by the scalar `r · ω^L`. Division is real division with zero inverse at zero.

Source: [E. Liu, *Industrial Policies in Production Networks* (§II.C, expenditure shares on
p. 1893 and the Domar weight formula before Definition 2 on p. 1894, note 4)][liu2019industrial].
The formula is specialized to the benchmark above; the source does not address the Lean
convention for division by zero. The positivity of equilibrium prices and final output is
derived here from the benchmark assumptions and invertibility of `I - Ω`. -/
theorem sales_eq_normalized_vecMul
    (S : ℕ) (L : ℝ) (hL : 0 < L)
    (F : (Fin S → ℝ) → ℝ)
    (hFcont : ContinuousOn F (Set.Ici 0))
    (hFdiff : ContDiffOn ℝ 1 F {x | ∀ j, 0 < x j})
    (hFhom : ∀ t : ℝ, 0 < t → ∀ x : Fin S → ℝ, 0 ≤ x → F (t • x) = t * F x)
    (hFstrict : ∀ x : Fin S → ℝ, 0 ≤ x → ∀ j : Fin S,
      StrictMonoOn (fun t : ℝ => F (Function.update x j t)) (Set.Ici 0))
    (hFconcave : ConcaveOn ℝ (Set.Ici 0) F)
    (z : Fin S → ℝ) (hz : ∀ i, 0 < z i)
    (Fi : Fin S → (Fin (S + 1) → ℝ) → ℝ)
    (hFicont : ∀ i, ContinuousOn (Fi i) (Set.Ici 0))
    (hFidiff : ∀ i, ContDiffOn ℝ 1 (Fi i) {u | ∀ k, 0 < u k})
    (hFiline : ∀ i, ∀ u : Fin (S + 1) → ℝ, 0 ≤ u → ∀ k, 0 < u k →
      DifferentiableAt ℝ (fun t : ℝ => Fi i (Function.update u k t)) (u k))
    (hFihom : ∀ i, ∀ t : ℝ, 0 < t → ∀ u : Fin (S + 1) → ℝ,
      0 ≤ u → Fi i (t • u) = t * Fi i u)
    (hFimono : ∀ i u v, 0 ≤ u → u ≤ v → Fi i u ≤ Fi i v)
    (hFiconcave : ∀ i, ConcaveOn ℝ (Set.Ici 0) (Fi i))
    (χ : Matrix (Fin S) (Fin S) ℝ) (hχ : ∀ i j, 0 ≤ χ i j) (e : EquilibriumData S) :
    let spec := (distortedEquilibrium S L hL F hFcont hFdiff hFhom hFstrict hFconcave z hz
      Fi hFicont hFidiff hFiline hFihom hFimono hFiconcave χ hχ).val
    let d := spec.derived e
    spec.IsEquilibrium e → (∀ i, 0 < e.Q i) → IsUnit (1 - d.Ω).det →
      let r := Matrix.vecMul d.β (1 - d.Ω)⁻¹
      d.γ = fun i => r i / (r ⬝ᵥ d.ωL) := by
  intro spec d he hQ hdet r
  by_cases hS : S = 0
  · subst hS
    funext i
    exact Fin.elim0 i
  have hspec := (distortedEquilibrium S L hL F hFcont hFdiff hFhom hFstrict hFconcave z hz
    Fi hFicont hFidiff hFiline hFihom hFimono hFiconcave χ hχ).property
  have hEq := (hspec.1 e).mp he
  obtain ⟨hW, -, -, -, -, -, -, -, -, -, ⟨v, hv, hFv, hPv, hmin, hYi⟩,
    hclear, hL_sum, -, -⟩ := hEq
  have hder := hspec.2 e he hQ
  obtain ⟨hΩ, hωL, hβ, hγ, -⟩ := hder
  have hP_pos : ∀ j, 0 < e.P j := final_price_pos hFhom hFstrict hv hFv hPv hmin
  have hPQ_pos : ∀ i, 0 < e.P i * e.Q i := fun i => mul_pos (hP_pos i) (hQ i)
  have hWL_pos : 0 < e.W * L := mul_pos hW hL
  have hbal : ∀ j, d.γ j = (e.Y / (e.W * L)) * d.β j + ∑ i, d.γ i * d.Ω i j := by
    intro j
    rw [hγ j, hβ j]
    have hsum : ∑ i, d.γ i * d.Ω i j = ∑ i, e.P j * e.M i j / (e.W * L) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hγ i, hΩ i j]
      have hPQne : e.P i * e.Q i ≠ 0 := (hPQ_pos i).ne'
      have hmul : e.P i * e.Q i / (e.W * L) * (e.P j * e.M i j / (e.P i * e.Q i)) =
          e.P i * e.Q i * (e.P j * e.M i j) / (e.P i * e.Q i) / (e.W * L) := by ring
      rw [hmul, mul_div_cancel_left₀ _ hPQne]
    rw [hsum]
    have hsumdiv : ∑ i, e.P j * e.M i j / (e.W * L) = (∑ i, e.P j * e.M i j) / (e.W * L) := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hsumdiv, ← mul_div_mul_comm]
    by_cases hY0 : e.Y = 0
    · have hYij : e.Yi j = 0 := by simp [hYi, hY0]
      simp [hclear j, hY0, hYij, Finset.mul_sum]
    · have hterm : e.Y * (e.P j * e.Yi j) / (e.W * L * e.Y) =
          e.P j * e.Yi j / (e.W * L) := by
        field_simp [hY0, hWL_pos.ne']
      rw [hterm, ← add_div, ← Finset.mul_sum, ← mul_add, ← hclear j]
  have hY_ne : e.Y ≠ 0 := by
    intro hY0
    have hvec : Matrix.vecMul d.γ (1 - d.Ω) = 0 := by
      funext j
      have hj := hbal j
      rw [hY0, zero_div, zero_mul, zero_add] at hj
      simp only [Matrix.vecMul, Matrix.sub_apply, Matrix.one_apply, dotProduct, mul_sub,
        Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Pi.zero_apply]
      linarith
    have hγ0 : d.γ = 0 := by
      have hinv := congrArg (fun x => Matrix.vecMul x (1 - d.Ω)⁻¹) hvec
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one,
        Matrix.zero_vecMul] at hinv
      exact hinv
    let i0 : Fin S := ⟨0, Nat.pos_of_ne_zero hS⟩
    have hi0 := congrFun hγ0 i0
    rw [hγ i0, Pi.zero_apply] at hi0
    exact (div_pos (hPQ_pos i0) hWL_pos).ne' hi0
  have hvec : Matrix.vecMul d.γ (1 - d.Ω) = (e.Y / (e.W * L)) • d.β := by
    funext j
    have hj := hbal j
    simp only [Matrix.vecMul, Matrix.sub_apply, Matrix.one_apply, dotProduct, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul]
    linarith
  have hγ_eq : d.γ = (e.Y / (e.W * L)) • r := by
    have hinv := congrArg (fun x => Matrix.vecMul x (1 - d.Ω)⁻¹) hvec
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one,
      Matrix.smul_vecMul] at hinv
    exact hinv
  have hdot : d.γ ⬝ᵥ d.ωL = 1 := by
    have hsum : d.γ ⬝ᵥ d.ωL = ∑ i, e.Li i / L := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hγ i, hωL i]
      have hPQne : e.P i * e.Q i ≠ 0 := (hPQ_pos i).ne'
      have hWne : e.W ≠ 0 := hW.ne'
      have hmul : e.P i * e.Q i / (e.W * L) * (e.W * e.Li i / (e.P i * e.Q i)) =
          (e.P i * e.Q i) * e.W * e.Li i / ((e.P i * e.Q i) * e.W) / L := by ring
      rw [hmul, mul_div_cancel_left₀ _ (mul_ne_zero hPQne hWne)]
    have hsumdiv : ∑ i, e.Li i / L = (∑ i, e.Li i) / L := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hsum, hsumdiv, ← hL_sum, div_self hL.ne']
  have hscal : (e.Y / (e.W * L)) * (r ⬝ᵥ d.ωL) = 1 := by
    rw [hγ_eq, smul_dotProduct, smul_eq_mul] at hdot
    exact hdot
  have hs_eq : e.Y / (e.W * L) = (r ⬝ᵥ d.ωL)⁻¹ := eq_inv_of_mul_eq_one_left hscal
  funext i
  rw [hγ_eq, hs_eq, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

end WantedExt.Economics.DistortedEquilibriumWanted
