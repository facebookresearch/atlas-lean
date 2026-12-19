/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.KrugmanCorePeriphery

/-!
# The symmetric steady state of the core–periphery model

In Krugman's core–periphery model, the even split of the skilled workers between the two regions
always has an instantaneous equilibrium with equal real wages: the symmetric one, with incomes
`1/2`, unit wages and equal price indices `G` with `G ^ (1 - σ) = (1 + T ^ (1 - σ)) / 2`. And
exchanging the names of the two regions turns an instantaneous equilibrium at the share `λ` into
one at the share `1 - λ`, so the set of shares with equal real wages is symmetric about `1/2`.

## Main results

* `Domains.Economics.KrugmanCorePeriphery.symmetric_steady_state`: the symmetric instantaneous
  equilibrium at the even split, and the symmetry of the set of shares with equal real wages.

## References

* [F. Robert-Nicoud, *The structure of simple 'New Economic Geography' models (or, On identical
  twins)* (§2.5, Lemma 1, p. 211)][robertnicoud2005structure]
-/

@[expose] public section

namespace Domains.Economics.KrugmanCorePeriphery

open WantedExt.Economics.KrugmanCorePeripheryWanted

/-- **The symmetric steady state of the core–periphery model.** In Krugman's core–periphery model
with expenditure share $0 < \mu < 1$, elasticity of substitution $\sigma > 1$, iceberg trade cost
$T > 1$ and migration speed $\gamma > 0$, let $v_j = w_j G_j^{-\mu}$ be the real wage in region $j$
and let $\mathcal L_0$ be the set of shares $\lambda \in [0, 1]$ of the skilled workers in region
$1$ at which some instantaneous equilibrium has $v_1 = v_2$. Then:
1. at $\lambda = 1/2$ the instantaneous equilibrium system has a symmetric solution, with
   $Y_1 = Y_2$, $G_1 = G_2$, $w_1 = w_2 = 1$ and $v_1 = v_2$; hence $1/2 \in \mathcal L_0$;
2. for every $\lambda_0 \in [0, 1]$, $\lambda_0 \in \mathcal L_0$ if and only if
   $1 - \lambda_0 \in \mathcal L_0$.

Source: [F. Robert-Nicoud, *The structure of simple 'New Economic Geography' models (or, On
identical twins)* (§2.5, Lemma 1, p. 211)][robertnicoud2005structure], which states that
$1/2 \in \mathcal L_0$ and the equivalence in 2. The symmetric solution with unit wages in 1 is
derived here. -/
theorem symmetric_steady_state (μ σ T γ : ℝ) (hμ : μ ∈ Set.Ioo 0 1) (hσ : 1 < σ) (hT : 1 < T)
    (hγ : 0 < γ) :
    (∃ e : InstantaneousData,
        (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.IsInstantaneous (1 / 2) e ∧
          e.income₁ = e.income₂ ∧ e.priceIndex₁ = e.priceIndex₂ ∧ e.wage₁ = 1 ∧ e.wage₂ = 1 ∧
          (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.realWage e.wage₁ e.priceIndex₁ =
            (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.realWage e.wage₂ e.priceIndex₂) ∧
      (1 / 2 : ℝ) ∈ (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.equalWageShares ∧
      ∀ lam₀ ∈ Set.Icc (0 : ℝ) 1,
        lam₀ ∈ (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.equalWageShares ↔
          1 - lam₀ ∈ (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.equalWageShares := by
  obtain ⟨-, -, -, -, -, -, hinst, -, -, -, hset⟩ :=
    (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).2
  -- The symmetric instantaneous equilibrium at the even split.
  have ha0 : 0 < (1 + T ^ (1 - σ)) / 2 := by positivity
  have hs : 1 - σ ≠ 0 := by linarith
  set a : ℝ := (1 + T ^ (1 - σ)) / 2 with ha
  set G : ℝ := a ^ (1 / (1 - σ)) with hG
  have hG0 : 0 < G := Real.rpow_pos_of_pos ha0 _
  have hG1 : G ^ (1 - σ) = a := by
    rw [hG, ← Real.rpow_mul ha0.le, one_div_mul_cancel hs, Real.rpow_one]
  have hG2 : G ^ (σ - 1) = a⁻¹ := by
    rw [hG, ← Real.rpow_mul ha0.le,
      show 1 / (1 - σ) * (σ - 1) = -1 by field_simp; ring, Real.rpow_neg_one]
  have hsym : (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.IsInstantaneous (1 / 2)
      ⟨1 / 2, 1 / 2, G, G, 1, 1⟩ := by
    rw [hinst]
    simp only [Real.one_rpow, mul_one, hG1, hG2]
    refine ⟨⟨by norm_num, by norm_num⟩, one_pos, one_pos, hG0, hG0, by ring, by ring,
      by rw [ha]; ring, by rw [ha]; ring, ?_, ?_⟩ <;> field_simp <;> ring
  have hhalf :
      (1 / 2 : ℝ) ∈ (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.equalWageShares := by
    rw [hset]
    exact ⟨⟨by norm_num, by norm_num⟩, _, hsym, rfl⟩
  -- Exchanging the regions maps an instantaneous equilibrium at `λ` to one at `1 - λ`.
  have hswap : ∀ (lam : ℝ) (e : InstantaneousData),
      (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.IsInstantaneous lam e →
        (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.IsInstantaneous (1 - lam)
          ⟨e.income₂, e.income₁, e.priceIndex₂, e.priceIndex₁, e.wage₂, e.wage₁⟩ := by
    intro lam e he
    obtain ⟨⟨h0, h1⟩, hw₁, hw₂, hG₁, hG₂, hY₁, hY₂, hP₁, hP₂, hW₁, hW₂⟩ := (hinst lam e).1 he
    refine (hinst _ _).2
      ⟨⟨by linarith, by linarith⟩, hw₂, hw₁, hG₂, hG₁, hY₂, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hY₁]
      ring
    · rw [hP₂]
      ring
    · rw [hP₁]
      ring
    · rw [hW₂]
      ring
    · rw [hW₁]
      ring
  have hmem : ∀ lam : ℝ,
      lam ∈ (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.equalWageShares →
        1 - lam ∈ (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.equalWageShares := by
    intro lam hlam
    rw [hset] at hlam ⊢
    obtain ⟨⟨h0, h1⟩, e, he, hv⟩ := hlam
    exact ⟨⟨by linarith, by linarith⟩, _, hswap lam e he, hv.symm⟩
  refine ⟨⟨_, hsym, rfl, rfl, rfl, rfl, rfl⟩, hhalf, fun lam₀ _ => ⟨hmem lam₀, fun h => ?_⟩⟩
  simpa using hmem _ h

end Domains.Economics.KrugmanCorePeriphery
