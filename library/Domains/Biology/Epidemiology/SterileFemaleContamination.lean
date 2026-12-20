/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Wild mosquito equilibrium and the sterile-female contamination bound

The wild population has quadratic aquatic mortality and residual fertility in matings with
sterile males. `releaseFree_mosquitoEquilibrium` gives a positive equilibrium in the absence of
releases. `sterileFemale_contamination_bound` compares the reproduction numbers at two female
densities under linear scaling of the squared reproduction number. It concerns the disease-free
comparison, not the existence of an endemic equilibrium.
-/

public noncomputable section

open Filter Set Topology

namespace Domains.Biology.Epidemiology.SterileFemaleContamination

/-- **Parameters of the sterile-insect release model with female contamination.**
Parameters for the wild mosquito population. Emergence, egg production, adult mortalities
and the coefficient of quadratic aquatic mortality are positive. The linear aquatic mortality
is nonnegative, the female fraction lies strictly between zero and one, and residual fertility
lies in $[0,1)$.

Source: [Y. Dumont and V. I. Yatat-Djeumen, *About contamination by sterile females and residual
male fertility on the effectiveness of the sterile insect technique* (§2, Theorems 1–6)
(not read; unverified)][dumont2023contamination]. -/
structure WildMosquitoParams where
  /-- Female fraction at emergence. -/
  r : ℝ
  /-- Emergence rate. -/
  γ : ℝ
  /-- Egg production rate. -/
  φ : ℝ
  /-- Linear aquatic mortality. -/
  μ₁ : ℝ
  /-- Density-dependent aquatic mortality coefficient. -/
  μ₂ : ℝ
  /-- Wild male mortality. -/
  μM : ℝ
  /-- Sterile male mortality. -/
  μMS : ℝ
  /-- Adult female mortality. -/
  μS : ℝ
  /-- Residual fertility of sterile males. -/
  ε : ℝ
  r_mem : r ∈ Ioo (0 : ℝ) 1
  γ_pos : 0 < γ
  φ_pos : 0 < φ
  μ₁_nonneg : 0 ≤ μ₁
  μ₂_pos : 0 < μ₂
  μM_pos : 0 < μM
  μMS_pos : 0 < μMS
  μS_pos : 0 < μS
  ε_mem : ε ∈ Ico (0 : ℝ) 1

/-- **Offspring number of the wild mosquito population.**
The basic offspring number $N=rγφ/(μ_S(γ+μ_1))$ of the wild population.

Source: [Y. Dumont and V. I. Yatat-Djeumen, *About contamination by sterile females and residual
male fertility on the effectiveness of the sterile insect technique* (§2, Theorems 1–6)
(not read; unverified)][dumont2023contamination]. -/
def WildMosquitoParams.wildOffspringNumber (p : WildMosquitoParams) : ℝ :=
  p.r * p.γ * p.φ / (p.μS * (p.γ + p.μ₁))

/-- **Wild-population vector field under sterile releases.**
Wild mosquito dynamics in the order aquatic stages, wild males, fertilised wild females.
For a male release rate $m$, the sterile male density is $s=m/μ_{MS}$. At $(A,M,F)$ the rates
are $φF-(γ+μ_1+μ_2 A)A$, $(1-r)γA-μ_M M$ and $((M+εs)/(M+s))rγA-μ_S F$. The quotient is
zero at a zero denominator; on the nonnegative orthant this case requires $m=M=0$.

Source: [Y. Dumont and V. I. Yatat-Djeumen, *About contamination by sterile females and residual
male fertility on the effectiveness of the sterile insect technique* (§2, Theorems 1–6)
(not read; unverified)][dumont2023contamination]. -/
def WildMosquitoParams.wildMosquitoField (p : WildMosquitoParams) (m : ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let s := m / p.μMS
  ![p.φ * x 2 - (p.γ + p.μ₁ + p.μ₂ * x 0) * x 0,
    (1 - p.r) * p.γ * x 0 - p.μM * x 1,
    (x 1 + p.ε * s) / (x 1 + s) * p.r * p.γ * x 0 - p.μS * x 2]

/-- **Release-free equilibrium of the wild mosquito population.**
With basic offspring number $N>1$ and no releases, a positive equilibrium has aquatic
density $A=(γ+μ_1)(N-1)/μ_2$, wild male density $(1-r)γA/μ_M$ and wild female density
$rγA/μ_S$.

Source: [Y. Dumont and V. I. Yatat-Djeumen, *About contamination by sterile females and residual
male fertility on the effectiveness of the sterile insect technique* (§2, Theorems 1–6)
(not read; unverified)][dumont2023contamination]. -/
theorem releaseFree_mosquitoEquilibrium (p : WildMosquitoParams) (hN : 1 < p.wildOffspringNumber) :
    let A := (p.γ + p.μ₁) * (p.wildOffspringNumber - 1) / p.μ₂
    let x := ![A, (1 - p.r) * p.γ * A / p.μM, p.r * p.γ * A / p.μS]
    (∀ i, 0 < x i) ∧ p.wildMosquitoField 0 x = 0 := by
  intro A x
  have hγ := add_pos_of_pos_of_nonneg p.γ_pos p.μ₁_nonneg
  have hA : 0 < A := div_pos (mul_pos hγ (sub_pos.mpr hN)) p.μ₂_pos
  have hM := div_pos (mul_pos (mul_pos (sub_pos.mpr p.r_mem.2) p.γ_pos) hA) p.μM_pos
  have hF := div_pos (mul_pos (mul_pos p.r_mem.1 p.γ_pos) hA) p.μS_pos
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact hA
    · exact hM
    · exact hF
  · have hmass : p.γ + p.μ₁ + p.μ₂ * A = p.r * p.γ * p.φ / p.μS := by
      dsimp [A, WildMosquitoParams.wildOffspringNumber]
      rw [mul_div_cancel₀ _ p.μ₂_pos.ne']
      field_simp [hγ.ne', p.μS_pos.ne']
      ring
    funext i
    fin_cases i <;> simp [WildMosquitoParams.wildMosquitoField, x, hmass, div_self hM.ne',
      mul_div_cancel₀ _ p.μM_pos.ne', mul_div_cancel₀ _ p.μS_pos.ne']
    ring

/-- **Sterile-female contamination bound from the female density ratio.**
Compare the virus reproduction number at sterile female density $cL/μ$ to one.
Let $W>0$ be the wild female recruitment rate without releases, $μ>0$ the common female
mortality, and $B>0$ the squared reproduction number at density $W/μ$. The squared number
scales linearly with female density. For a contamination fraction $0≤c≤1$ and a total release
rate $L>0$, the reproduction number is below one exactly when $cL<W/B$, equivalently
$c<(W/B)/L$. This last upper bound decreases strictly to zero as the total rate increases.

Source: [Y. Dumont and V. I. Yatat-Djeumen, *About contamination by sterile females and residual
male fertility on the effectiveness of the sterile insect technique* (§3, Propositions 1–2 and
remarks on the female release threshold) (not read; unverified)][dumont2023contamination]. -/
theorem sterileFemale_contamination_bound {W μ B c L : ℝ} (hW : 0 < W) (hμ : 0 < μ) (hB : 0 < B)
    (hc : c ∈ Icc (0 : ℝ) 1) (hL : 0 < L) :
    (Real.sqrt (B * (c * L / μ / (W / μ))) < 1 ↔ c * L < W / B) ∧
    (c * L < W / B ↔ c < W / B / L) ∧
    StrictAntiOn (fun l : ℝ => W / B / l) (Ioi 0) ∧
    Tendsto (fun l : ℝ => W / B / l) atTop (𝓝 0) := by
  refine ⟨?_, (lt_div_iff₀ hL).symm, fun _ hl _ _ h => div_lt_div_of_pos_left (div_pos hW hB)
    hl h, tendsto_id.const_div_atTop _⟩
  rw [div_div_div_cancel_right₀ hμ.ne',
    Real.sqrt_lt (mul_nonneg hB.le (div_nonneg (mul_nonneg hc.1 hL.le) hW.le)) zero_le_one,
    one_pow, ← mul_div_assoc, div_lt_one hW, lt_div_iff₀ hB, mul_comm B]

end Domains.Biology.Epidemiology.SterileFemaleContamination
