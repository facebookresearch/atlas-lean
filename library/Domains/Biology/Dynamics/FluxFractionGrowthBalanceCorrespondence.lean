/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.FluxFractionGrowthBalance

/-!
# Balanced growth states and feasible flux fractions

The density-constrained formulation relates balanced growth states with positive total protein to
feasible flux fractions at which the growth function is defined and positive.
-/

public section

namespace Domains.Biology.FluxFractionGrowthBalance

open Matrix WantedExt.Biology.FluxFractionGrowthBalanceWanted
open scoped BigOperators

private theorem sum_mulVec {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (f : J → ℝ) :
    ∑ i, (M *ᵥ f) i = columnSums M ⬝ᵥ f := by
  simp only [Matrix.mulVec_apply_eq_sum, columnSums, dotProduct, Finset.sum_mul]
  exact Finset.sum_comm

private theorem proteinRow_mulVec {I J : Type*} [Fintype J]
    (M : Matrix I J ℝ) (a : I) (r : J) (hprotein : ∀ j, j ≠ r → M a j = 0)
    (f : J → ℝ) : (M *ᵥ f) a = M a r * f r := by
  classical
  rw [Matrix.mulVec_apply_eq_sum]
  exact Finset.sum_eq_single r (fun j _ hj => by rw [hprotein j hj, zero_mul])
    (fun h => (h (Finset.mem_univ r)).elim)

/-- In the density-constrained flux-fraction formulation, let $I$ and $J$ be finite types of
reactants and reactions, $M$ a real $I\times J$ mass-fraction matrix, $a$ the total-protein row,
$r$ the ribosome and $\rho>0$ the density. The ribosome is not a transport, has $M_{ar}>0$, and
$M_{aj}=0$ for $j\ne r$. Column sums vanish for the ribosome and non-transport reactions and
are nonzero for transports. In the fixed environment $x$, the turnover times $\tau(c,x)$ are
nonzero on their common domain $D(c,x)$.

For a balanced growth state $(c,p,v)$ at positive rate $\mu$ with $c_a>0$, its flux fractions
$f=v/(\mu\rho)$ are feasible, the denominator $f\cdot\tau(f)$ is nonzero, and the growth function
at $f$ equals $\mu$. Conversely, if $f$ is feasible, $f\cdot\tau(f)\ne 0$ and the growth function
has value $\mu>0$ there, then $c=\rho Mf$, $v=\mu\rho f$ and $p=\mu\rho(f\odot\tau(f))$ form a
balanced growth state at rate $\mu$. Here $\tau(f)=\tau(\rho Mf,x)$, $\odot$ is pointwise
multiplication, and feasibility means $D(\rho Mf,x)$, $\gamma\cdot f=1$, $f\odot\tau(f)\ge0$
and $Mf\ge0$, where $\gamma$ is the vector of column sums and inequalities are entrywise.

Source: [H. Dourado, W. Liebermeister, O. Ebenhöh and M. J. Lercher, *Mathematical properties of
optimal fluxes in cellular reaction networks at balanced growth* ("A reformulation in terms of
flux fractions f", Eqs. (9)–(21) and the paragraph after
Eq. (18))][dourado2023optimalfluxes] (not read; unverified). -/
lemma balancedGrowthStatesCorrespondToFeasibleFluxFractions
    {I J X : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (τ : (I → ℝ) → X → J → ℝ) (D : (I → ℝ) → X → Prop)
    (a : I) (r : J) (transport : Set J) (ρ : ℝ) (x : X)
    (hρ : 0 < ρ) (hprotein : ∀ j, j ≠ r → M a j = 0) (hribosome : 0 < M a r)
    (hr_not_transport : r ∉ transport) (hγr : columnSums M r = 0)
    (hγe : ∀ j, j ≠ r → j ∉ transport → columnSums M j = 0)
    (hγs : ∀ j ∈ transport, columnSums M j ≠ 0)
    (hτ : ∀ c, D c x → ∀ j, τ c x j ≠ 0) :
    let ⟨state, _, flux, turnover, _, growth, feasible, _⟩ :=
      fluxFractionFormulationOfGrowthBalanceAnalysis M τ D a r transport ρ x
        hρ hprotein hribosome hr_not_transport hγr hγe hγs hτ
    (∀ μ c p v, state μ c p v → 0 < c a →
      let f := flux μ v
      f ∈ feasible ∧ f ⬝ᵥ turnover f ≠ 0 ∧ growth f = μ) ∧
    (∀ f, f ∈ feasible → f ⬝ᵥ turnover f ≠ 0 → 0 < growth f →
      state (growth f) (ρ • (M *ᵥ f))
        ((growth f * ρ) • (f * turnover f)) ((growth f * ρ) • f)) := by
  constructor
  · intro μ c p v h hca
    change IsBalancedGrowthState M τ D a ρ x μ c p v at h
    obtain ⟨hD, hμ, hmass, hkin, htotal, hdensity, hc, hp⟩ := h
    let f := fluxFractions μ ρ v
    change f ∈ feasibleFluxFractions M τ D ρ x ∧
      f ⬝ᵥ fractionTurnover M τ ρ x f ≠ 0 ∧ growthFunction M τ a r ρ x f = μ
    have hv : v = (μ * ρ) • f := by
      funext j
      exact (mul_div_cancel₀ _ (mul_ne_zero hμ.ne' hρ.ne')).symm
    have hc' : ρ • (M *ᵥ f) = c := by
      have hmass' : μ • (ρ • (M *ᵥ f)) = μ • c := by
        rw [← mul_smul, ← Matrix.mulVec_smul, ← hv, hmass]
      funext i
      exact mul_left_cancel₀ hμ.ne' (congrFun hmass' i)
    have hp' : p = (μ * ρ) • (f * fractionTurnover M τ ρ x f) := by
      rw [fractionTurnover, hc']
      calc
        p = v * τ c x := hkin
        _ = _ := by rw [hv, smul_mul_assoc]
    have hcols : columnSums M ⬝ᵥ f = 1 := by
      have hs := congrArg (fun b : I → ℝ => ∑ i, b i) hc'
      change (∑ i, ρ * (M *ᵥ f) i) = ∑ i, c i at hs
      rw [← Finset.mul_sum, sum_mulVec, ← hdensity] at hs
      exact mul_left_cancel₀ hρ.ne' (hs.trans (mul_one ρ).symm)
    have hscaled : (μ * ρ) * (f ⬝ᵥ fractionTurnover M τ ρ x f) = c a := by
      rw [htotal, hp', dotProduct, Finset.mul_sum]
      rfl
    have hden : f ⬝ᵥ fractionTurnover M τ ρ x f ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hscaled
      exact hca.ne' hscaled.symm
    refine ⟨⟨?_, hcols, ?_, ?_⟩, hden, ?_⟩
    · simpa only [hc'] using hD
    · rw [hp'] at hp
      exact fun j => nonneg_of_mul_nonneg_right (hp j) (mul_pos hμ hρ)
    · rw [← hc'] at hc
      exact fun i => nonneg_of_mul_nonneg_right (hc i) hρ
    · apply (div_eq_iff hden).2
      apply mul_left_cancel₀ hρ.ne'
      calc
        ρ * (M a r * f r) = c a := by
          rw [← proteinRow_mulVec M a r hprotein f, ← hc']
          rfl
        _ = (μ * ρ) * (f ⬝ᵥ fractionTurnover M τ ρ x f) := hscaled.symm
        _ = _ := by rw [mul_comm μ ρ, mul_assoc]
  · intro f hf hden hμ
    change f ∈ feasibleFluxFractions M τ D ρ x at hf
    obtain ⟨hD, hcols, hfp, hfc⟩ := hf
    let μ := growthFunction M τ a r ρ x f
    change 0 < μ at hμ
    change f ⬝ᵥ fractionTurnover M τ ρ x f ≠ 0 at hden
    change IsBalancedGrowthState M τ D a ρ x μ (ρ • (M *ᵥ f))
      ((μ * ρ) • (f * fractionTurnover M τ ρ x f)) ((μ * ρ) • f)
    refine ⟨hD, hμ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.mulVec_smul, mul_smul]
    · rw [fractionTurnover, smul_mul_assoc]
    · change ρ * (M *ᵥ f) a = ∑ j, (μ * ρ) * (f j * fractionTurnover M τ ρ x f j)
      rw [proteinRow_mulVec M a r hprotein f, ← Finset.mul_sum, mul_comm μ ρ, mul_assoc]
      exact congrArg (ρ * ·) (div_mul_cancel₀ _ hden).symm
    · change ρ = ∑ i, ρ * (M *ᵥ f) i
      rw [← Finset.mul_sum, sum_mulVec, hcols, mul_one]
    · exact fun i => mul_nonneg hρ.le (hfc i)
    · exact fun j => mul_nonneg (mul_pos hμ hρ).le (hfp j)

end Domains.Biology.FluxFractionGrowthBalance
