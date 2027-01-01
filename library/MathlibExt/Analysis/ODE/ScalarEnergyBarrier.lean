/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.EReal.Lemmas
import MathlibExt.Analysis.ODE.BandBarrier

/-!
# A scalar energy barrier for cubic growth and residual forcing

Let $C, \lambda, \varepsilon > 0$ with $4 C \varepsilon < \lambda^2$. A continuous nonnegative
energy $E$ whose square obeys $\frac{d}{d\tau} E^2 \le C E^3 - \lambda E^2 + \varepsilon E$ stays
below the level $\sqrt{\varepsilon / C}$ when it starts below it.

## Main results

* `scalar_energy_barrier`: the barrier on an interval $[0, S)$ for $S \in [-\infty, \infty]$.

## References

* [J. Chen, T. Y. Hou and D. Huang, *Asymptotically self-similar blowup of the Hou–Luo model
  for the 3D Euler equations* (§3.13, equation (3.59))][chen2022asymptotically]
  (not read; unverified)
-/

public section

namespace MathlibExt.Analysis.ODE.ScalarEnergyBarrier

open Set Filter Topology

/-- **Scalar energy barrier for cubic growth and residual forcing.** Let $S \in [-\infty, \infty]$
and
let $E : [0, S) \to [0, \infty)$ be continuous with $E^2$ differentiable on $(0, S)$. Suppose
$C, \lambda, \varepsilon > 0$ and

$$
\frac{d}{d\tau} E(\tau)^2 \le C E(\tau)^3 - \lambda E(\tau)^2 + \varepsilon E(\tau)
\qquad (0 < \tau < S).
$$

If $4 C \varepsilon < \lambda^2$ and $E(0) < \sqrt{\varepsilon / C}$, then
$E(\tau) < \sqrt{\varepsilon / C}$ for every $\tau \in [0, S)$.

Here $S$ is an extended real, $E$ is a function on $\mathbb R$ whose values matter only on
$[0, S)$, and the derivative is `deriv` of $\tau \mapsto E(\tau)^2$. The cited statement takes
$0 < S \le \infty$; for $S \le 0$ the interval $[0, S)$ is empty and the conclusion is vacuous.

Source: as stated on the repository page `graph/roadmap/Analysis/fixed-point-theory/`
`radii-polynomial-and-pde-cap/hou-luo-scalar-energy-barrier.md`, which credits [J. Chen,
T. Y. Hou and D. Huang, *Asymptotically self-similar blowup of the Hou–Luo model for the 3D
Euler equations* (§3.13, equation (3.59))][chen2022asymptotically] (not read; unverified). -/
theorem scalar_energy_barrier {S : EReal} {E : ℝ → ℝ} {C lam ε : ℝ}
    (hcont : ContinuousOn E {τ | 0 ≤ τ ∧ (τ : EReal) < S})
    (hnonneg : ∀ τ : ℝ, 0 ≤ τ → (τ : EReal) < S → 0 ≤ E τ)
    (hdiff : DifferentiableOn ℝ (fun τ => E τ ^ 2) {τ | 0 < τ ∧ (τ : EReal) < S})
    (hineq : ∀ τ : ℝ, 0 < τ → (τ : EReal) < S →
      deriv (fun t => E t ^ 2) τ ≤ C * E τ ^ 3 - lam * E τ ^ 2 + ε * E τ)
    (hC : 0 < C) (hlam : 0 < lam) (hε : 0 < ε) (hgap : 4 * C * ε < lam ^ 2)
    (h0 : E 0 < Real.sqrt (ε / C)) :
    ∀ τ : ℝ, 0 ≤ τ → (τ : EReal) < S → E τ < Real.sqrt (ε / C) := by
  set ρ := Real.sqrt (ε / C) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.2 (div_pos hε hC)
  have hρsq : ρ ^ 2 = ε / C := Real.sq_sqrt (div_pos hε hC).le
  have hCρ : C * ρ ^ 2 = ε := by rw [hρsq]; field_simp
  -- `λ ρ > 2 ε`, from `λ² > 4 C ε`.
  have hlamρ : 2 * ε < lam * ρ := by
    have h1 : (2 * ε) ^ 2 < (lam * ρ) ^ 2 := by
      have : (lam * ρ) ^ 2 = lam ^ 2 * (ε / C) := by rw [mul_pow, hρsq]
      rw [this]
      have hεC : 0 < ε / C := div_pos hε hC
      calc (2 * ε) ^ 2 = 4 * C * ε * (ε / C) := by field_simp; ring
        _ < lam ^ 2 * (ε / C) := mul_lt_mul_of_pos_right hgap hεC
    have hpos : 0 < 2 * ε + lam * ρ := by nlinarith [mul_pos hlam hρ]
    nlinarith [h1, hpos]
  -- The value of the right-hand side at level `ρ` is negative.
  have hneg : C * ρ ^ 3 - lam * ρ ^ 2 + ε * ρ < 0 := by
    have : C * ρ ^ 3 - lam * ρ ^ 2 + ε * ρ = ρ * (2 * ε - lam * ρ) := by
      have h3 : C * ρ ^ 3 = ρ * (C * ρ ^ 2) := by ring
      rw [h3, hCρ]; ring
    rw [this]
    exact mul_neg_of_pos_of_neg hρ (by linarith)
  intro τ₁ hτ₁0 hτ₁S
  by_contra hcon'
  have hcon : ρ ≤ E τ₁ := not_lt.mp hcon'
  -- The first time in `[0, τ₁]` at which `E` reaches `ρ`.
  set A := Icc 0 τ₁ ∩ E ⁻¹' Ici ρ with hA
  have hsub : Icc 0 τ₁ ⊆ {τ | 0 ≤ τ ∧ (τ : EReal) < S} := fun t ht =>
    ⟨ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 ht.2) hτ₁S⟩
  have hAclosed : IsClosed A :=
    (hcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hAne : A.Nonempty := ⟨τ₁, ⟨⟨hτ₁0, le_rfl⟩, hcon⟩⟩
  have hAbdd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  set τs := sInf A with hτs
  have hτsA : τs ∈ A := hAclosed.csInf_mem hAne hAbdd
  have hbefore : ∀ t, 0 ≤ t → t < τs → E t < ρ := by
    intro t ht0 hts
    by_contra hge'
    have hge : ρ ≤ E t := not_lt.mp hge'
    have : t ∈ A := ⟨⟨ht0, (hts.trans_le hτsA.1.2).le⟩, hge⟩
    exact absurd (csInf_le hAbdd this) (not_le.2 hts)
  have hτs0 : 0 < τs := by
    rcases (hτsA.1.1).lt_or_eq with h | h
    · exact h
    · exfalso
      have : ρ ≤ E 0 := by rw [h]; exact hτsA.2
      exact absurd h0 (not_lt.2 this)
  have hτsS : (τs : EReal) < S := lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hτsA.1.2) hτ₁S
  -- An open neighbourhood of `τs` inside the domain.
  have hUopen : IsOpen {τ : ℝ | 0 < τ ∧ (τ : EReal) < S} :=
    isOpen_Ioi.inter (isOpen_lt continuous_coe_real_ereal continuous_const)
  have hτsU : τs ∈ {τ : ℝ | 0 < τ ∧ (τ : EReal) < S} := ⟨hτs0, hτsS⟩
  have hUsub : {τ : ℝ | 0 < τ ∧ (τ : EReal) < S} ⊆ {τ | 0 ≤ τ ∧ (τ : EReal) < S} :=
    fun t ht => ⟨ht.1.le, ht.2⟩
  have hEcont : ContinuousAt E τs :=
    (hcont.mono hUsub).continuousAt (hUopen.mem_nhds hτsU)
  -- `E τs = ρ`.
  have hEτs : E τs = ρ := by
    refine le_antisymm ?_ hτsA.2
    have hlim : Tendsto E (𝓝[<] τs) (𝓝 (E τs)) := hEcont.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hτs0] with t ht
    exact (hbefore t ht.1.le ht.2).le
  -- The derivative of `E ^ 2` at `τs` is negative.
  set g : ℝ → ℝ := fun t => E t ^ 2 with hg
  have hgdiff : DifferentiableAt ℝ g τs := hdiff.differentiableAt (hUopen.mem_nhds hτsU)
  have hgneg : deriv g τs < 0 := by
    have := hineq τs hτs0 hτsS
    rw [hEτs] at this
    exact this.trans_lt hneg
  -- But `E ^ 2 < ρ ^ 2 = E τs ^ 2` just before `τs`, so that derivative is nonnegative.
  have hgnonneg : 0 ≤ deriv g τs := by
    refine MathlibExt.Analysis.ODE.BandBarrier.deriv_nonneg_of_first_hit (v := ρ ^ 2) hτs0
      hgdiff.hasDerivAt (fun t ht => ?_) (by simp only [hg, hEτs])
    have h1 : E t < ρ := hbefore t ht.1 ht.2
    have h2 : 0 ≤ E t := hnonneg t ht.1 (lt_trans (EReal.coe_lt_coe_iff.2 ht.2) hτsS)
    simp only [hg]
    nlinarith
  exact absurd hgneg (not_lt.2 hgnonneg)

end MathlibExt.Analysis.ODE.ScalarEnergyBarrier
