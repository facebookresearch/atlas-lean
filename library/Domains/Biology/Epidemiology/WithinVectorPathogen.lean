/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.RosenzweigMacArthur
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A within-vector predator–prey model of dengue: global attraction of the disease-free equilibrium

Susceptible vectors `S` are the prey and the pathogen population `P` is the predator. With vector
competence `v_c`, vector growth rate `μ_v`, carrying capacity `K`, attack rate `β_v`, handling time
`E_p`, conversion efficiency `α` and pathogen inactivation rate `δ`, all positive (`Params`), the
model is

  `S' = v_c μ_v S (1 - S / (v_c K)) - β_v v_c S P / (1 + β_v v_c E_p S)`,
  `P' = α β_v v_c S P / (1 + β_v v_c E_p S) - δ P`

(`Params.field`, `Params.IsSolution`), and its disease-free equilibrium is `(v_c K, 0)`
(`Params.diseaseFreeEq`).

It is the Rosenzweig–MacArthur model of `Domains.Biology.Ecology.RosenzweigMacArthur` with prey
growth rate `γ = v_c μ_v`, carrying capacity `v_c K`, maximal predation rate `m = α / E_p`,
half-saturation constant `a = 1 / (β_v v_c E_p)`, yield `y = α` and predator death rate `D₀ = δ`
(`Params.toRosenzweigMacArthur`): the two vector fields agree at every state
(`Params.field_eq`), since `1 + β_v v_c E_p S = β_v v_c E_p (a + S)`. Its break-even prey density
is `λ = δ / (β_v v_c (α - δ E_p))` (`Params.lam_toRosenzweigMacArthur`), and
`v_c K ≤ λ` exactly when `v_c² ≤ δ / (β_v K (α - δ E_p))` for `α > δ E_p`.

## Main definitions

* `Params`: the parameters `v_c, μ_v, K, β_v, E_p, α, δ > 0`.
* `Params.field`, `Params.IsSolution`: the vector field and its solutions on `[0, ∞)`.
* `Params.diseaseFreeEq`: the disease-free equilibrium `(v_c K, 0)`.
* `Params.toRosenzweigMacArthur`: the same model as a Rosenzweig–MacArthur model.

## Main results

* `Params.tendsto_diseaseFreeEq`: if `v_c² < δ / (β_v K (α - δ E_p))` (with `α > δ E_p`), every
  solution on `[0, ∞)` with `S(0) > 0` and `P(0) > 0` converges to `(v_c K, 0)`.
* `Params.sqrt_le_vc_of_not_tendsto`: if some solution on `[0, ∞)` with `S(0) > 0` and
  `P(0) > 0` has a pathogen population that does not tend to `0`, then
  `v_c ≥ √(δ / (β_v K (α - δ E_p)))` (for `α > δ E_p`).

## Implementation notes

The source calls the disease-free equilibrium globally stable, meaning stable for almost all
initial conditions; what is proved here is convergence to it from every initial state with
`S(0) > 0` and `P(0) > 0`, that is, from the whole open positive quadrant. Lyapunov stability
of the equilibrium is not stated. The convergence is
`Domains.Biology.Ecology.RosenzweigMacArthur.Params.tendsto_preyOnly` (its case `m > D₀`,
`K ≤ λ`) applied to `Params.toRosenzweigMacArthur`. The source's side condition `α > δ E_p`
follows from the threshold inequality itself, whose right side must be positive
(`Params.δ_mul_Ep_lt_α_of_vc_sq_lt`), so both theorems keep it from the source as the unused
hypothesis `_hα`.

## References

* P. Chathurangika, T. Peiris, L. S. Premadasa and S. S. N. Perera, *Vector Traits Shape Disease
  Persistence: A Predator Prey Approach to Dengue*, Bull. Math. Biol. 88 (2026), 191, model
  (2a)–(2b) and Theorem 3.4, <https://doi.org/10.1007/s11538-026-01764-7>.
-/

@[expose] public section

open Filter Topology

namespace Domains.Biology.Epidemiology.WithinVectorPathogen

/-- **Within-vector model parameters.** The parameters of the within-vector predator–prey model
of dengue, all positive: vector competence `v_c`, vector growth rate `μ_v`, carrying capacity `K`,
attack rate `β_v`, handling time `E_p`, conversion efficiency `α` and pathogen inactivation
rate `δ`.

Source: P. Chathurangika, T. Peiris, L. S. Premadasa and S. S. N. Perera, "Vector Traits Shape
Disease Persistence: A Predator Prey Approach to Dengue", Bull. Math. Biol. 88 (2026), 191,
model (2a)–(2b). -/
structure Params where
  /-- Vector competence `v_c`. -/
  vc : ℝ
  /-- Vector growth rate `μ_v`. -/
  μv : ℝ
  /-- Carrying capacity `K`. -/
  K : ℝ
  /-- Attack rate `β_v`. -/
  βv : ℝ
  /-- Handling time `E_p`. -/
  Ep : ℝ
  /-- Conversion efficiency `α`. -/
  α : ℝ
  /-- Pathogen inactivation rate `δ`. -/
  δ : ℝ
  /-- The vector competence is positive. -/
  vc_pos : 0 < vc
  /-- The vector growth rate is positive. -/
  μv_pos : 0 < μv
  /-- The carrying capacity is positive. -/
  K_pos : 0 < K
  /-- The attack rate is positive. -/
  βv_pos : 0 < βv
  /-- The handling time is positive. -/
  Ep_pos : 0 < Ep
  /-- The conversion efficiency is positive. -/
  α_pos : 0 < α
  /-- The pathogen inactivation rate is positive. -/
  δ_pos : 0 < δ

namespace Params

variable (p : Params)

/-- **Within-vector vector field.** The vector field
`(v_c μ_v S (1 - S / (v_c K)) - β_v v_c S P / (1 + β_v v_c E_p S),
α β_v v_c S P / (1 + β_v v_c E_p S) - δ P)` at `(S, P)`, for all real `S` and `P`, with a
quotient by `1 + β_v v_c E_p S = 0` read as `0`.

Source: Chathurangika, Peiris, Premadasa and Perera (2026), model (2a)–(2b). -/
noncomputable def field (z : ℝ × ℝ) : ℝ × ℝ :=
  (p.vc * p.μv * z.1 * (1 - z.1 / (p.vc * p.K)) -
      p.βv * p.vc * z.1 * z.2 / (1 + p.βv * p.vc * p.Ep * z.1),
    p.α * p.βv * p.vc * z.1 * z.2 / (1 + p.βv * p.vc * p.Ep * z.1) - p.δ * z.2)

/-- **Solution of the within-vector model.** `z = (S, P)` solves the model on `[0, ∞)`:
`z'(t) = field (z t)` for every `t ≥ 0`, the derivative at `t = 0` being two-sided, from any
initial point `z(0)`.

Source: Chathurangika, Peiris, Premadasa and Perera (2026), model (2a)–(2b). -/
def IsSolution (z : ℝ → ℝ × ℝ) : Prop := ∀ t : ℝ, 0 ≤ t → HasDerivAt z (p.field (z t)) t

/-- **Disease-free equilibrium.** The point `(v_c K, 0)`: the vectors at their carrying capacity
`v_c K` and no pathogen.

Source: Chathurangika, Peiris, Premadasa and Perera (2026), Theorem 3.4. -/
def diseaseFreeEq : ℝ × ℝ := (p.vc * p.K, 0)

/-- **The within-vector model as a Rosenzweig–MacArthur model.** The Rosenzweig–MacArthur
parameters with prey growth rate `γ = v_c μ_v`, carrying capacity `v_c K`, maximal predation rate
`m = α / E_p`, half-saturation constant `a = 1 / (β_v v_c E_p)`, yield `y = α` and predator death
rate `D₀ = δ`; their vector field is the within-vector one at every state (`field_eq`). -/
noncomputable def toRosenzweigMacArthur : Ecology.RosenzweigMacArthur.Params where
  γ := p.vc * p.μv
  K := p.vc * p.K
  m := p.α / p.Ep
  a := 1 / (p.βv * p.vc * p.Ep)
  y := p.α
  D₀ := p.δ
  γ_pos := mul_pos p.vc_pos p.μv_pos
  K_pos := mul_pos p.vc_pos p.K_pos
  m_pos := div_pos p.α_pos p.Ep_pos
  a_pos := one_div_pos.2 (mul_pos (mul_pos p.βv_pos p.vc_pos) p.Ep_pos)
  y_pos := p.α_pos
  D₀_pos := p.δ_pos

/-- The within-vector vector field equals the vector field of the Rosenzweig–MacArthur model
`toRosenzweigMacArthur` at every state `(S, P)`, including the state where both quotients have a
zero denominator. -/
theorem field_eq (z : ℝ × ℝ) : p.field z = p.toRosenzweigMacArthur.field z := by
  obtain ⟨S, P⟩ := z
  have hc : 0 < p.βv * p.vc * p.Ep := mul_pos (mul_pos p.βv_pos p.vc_pos) p.Ep_pos
  have hEp := p.Ep_pos.ne'
  have hα := p.α_pos.ne'
  have hβ := p.βv_pos.ne'
  have hvc := p.vc_pos.ne'
  have hden : 1 + p.βv * p.vc * p.Ep * S =
      p.βv * p.vc * p.Ep * (1 / (p.βv * p.vc * p.Ep) + S) := by
    rw [mul_add, mul_one_div_cancel hc.ne']
  have key : ∀ X : ℝ, X / (1 + p.βv * p.vc * p.Ep * S) =
      X / (p.βv * p.vc * p.Ep) / (1 / (p.βv * p.vc * p.Ep) + S) := fun X => by
    rw [hden, div_mul_eq_div_div]
  have h₁ : p.βv * p.vc * S * P / (p.βv * p.vc * p.Ep) = p.α / p.Ep / p.α * P * S := by
    field_simp
  have h₂ : p.α * p.βv * p.vc * S * P / (p.βv * p.vc * p.Ep) = p.α / p.Ep * S * P := by
    field_simp
  simp only [field, Ecology.RosenzweigMacArthur.Params.field, toRosenzweigMacArthur,
    Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [key, h₁]
  · rw [key, h₂]
    ring

/-- A curve solves the within-vector model exactly when it solves the Rosenzweig–MacArthur model
`toRosenzweigMacArthur`. -/
theorem isSolution_iff (z : ℝ → ℝ × ℝ) :
    p.IsSolution z ↔ p.toRosenzweigMacArthur.IsSolution z := by
  simp only [IsSolution, Ecology.RosenzweigMacArthur.Params.IsSolution, field_eq]

/-- The break-even prey density of `toRosenzweigMacArthur` is `δ / (β_v v_c (α - δ E_p))`, for
all parameters (both sides read as `0` when `α = δ E_p`). -/
theorem lam_toRosenzweigMacArthur :
    p.toRosenzweigMacArthur.lam = p.δ / (p.βv * p.vc * (p.α - p.δ * p.Ep)) := by
  have hEp := p.Ep_pos
  have hδ := p.δ_pos
  have hβ := p.βv_pos
  have hvc := p.vc_pos
  simp only [Ecology.RosenzweigMacArthur.Params.lam, toRosenzweigMacArthur]
  rw [div_div p.α p.Ep p.δ, div_sub_one (by positivity), mul_comm p.Ep p.δ]
  by_cases h : p.α - p.δ * p.Ep = 0
  · simp [h]
  · field_simp

/-- The threshold inequality `v_c² < δ / (β_v K (α - δ E_p))` forces `α > δ E_p`: otherwise its
right side would be at most `0`. -/
theorem δ_mul_Ep_lt_α_of_vc_sq_lt (hvc : p.vc ^ 2 < p.δ / (p.βv * p.K * (p.α - p.δ * p.Ep))) :
    p.δ * p.Ep < p.α := by
  have hβ := p.βv_pos
  have hK := p.K_pos
  by_contra hneg
  have hd : p.βv * p.K * (p.α - p.δ * p.Ep) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [not_lt.1 hneg])
  have hle : p.δ / (p.βv * p.K * (p.α - p.δ * p.Ep)) ≤ 0 := by
    rw [div_eq_mul_inv]
    exact mul_nonpos_of_nonneg_of_nonpos p.δ_pos.le (inv_nonpos.2 hd)
  nlinarith [sq_nonneg p.vc]

/-- **Global attraction of the disease-free equilibrium.** If
`v_c² < δ / (β_v K (α - δ E_p))`, every solution `(S, P)` of the within-vector model on `[0, ∞)`
with `S(0) > 0` and `P(0) > 0` converges to the disease-free equilibrium `(v_c K, 0)`.

The source states this under `α > δ E_p`; the threshold inequality implies it
(`δ_mul_Ep_lt_α_of_vc_sq_lt`), so the hypothesis `_hα` is kept from the source but not used. The
source's "globally stable" (stable for almost all initial conditions) is stated here as
convergence from every initial state in the open positive quadrant; Lyapunov stability is not
stated.

Source: Chathurangika, Peiris, Premadasa and Perera (2026), Theorem 3.4. -/
theorem tendsto_diseaseFreeEq (_hα : p.δ * p.Ep < p.α)
    (hvc : p.vc ^ 2 < p.δ / (p.βv * p.K * (p.α - p.δ * p.Ep))) {z : ℝ → ℝ × ℝ}
    (hz : p.IsSolution z) (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2) :
    Tendsto z atTop (𝓝 p.diseaseFreeEq) := by
  have hβ := p.βv_pos
  have hK := p.K_pos
  have hvc0 := p.vc_pos
  have hEp := p.Ep_pos
  have hden : 0 < p.α - p.δ * p.Ep := by linarith [p.δ_mul_Ep_lt_α_of_vc_sq_lt hvc]
  have hD : p.toRosenzweigMacArthur.D₀ < p.toRosenzweigMacArthur.m := by
    change p.δ < p.α / p.Ep
    rw [lt_div_iff₀ hEp]
    linarith
  have hKlam : p.toRosenzweigMacArthur.K ≤ p.toRosenzweigMacArthur.lam := by
    rw [lam_toRosenzweigMacArthur]
    change p.vc * p.K ≤ p.δ / (p.βv * p.vc * (p.α - p.δ * p.Ep))
    rw [lt_div_iff₀ (mul_pos (mul_pos hβ hK) hden)] at hvc
    rw [le_div_iff₀ (mul_pos (mul_pos hβ hvc0) hden)]
    have heq : p.vc * p.K * (p.βv * p.vc * (p.α - p.δ * p.Ep)) =
        p.vc ^ 2 * (p.βv * p.K * (p.α - p.δ * p.Ep)) := by ring
    linarith
  exact p.toRosenzweigMacArthur.tendsto_preyOnly (Or.inr ⟨hD, hKlam⟩) z
    ((p.isSolution_iff z).1 hz) h₀₁ h₀₂

/-- **Pathogen persistence needs enough vector competence.** If some solution `(S, P)` of the
within-vector model on `[0, ∞)` with `S(0) > 0` and `P(0) > 0` has a pathogen population `P`
that does not tend to `0`, then `v_c ≥ √(δ / (β_v K (α - δ E_p)))`.

The source states this under `α > δ E_p`, where the square root is that of a positive number; the
proof does not use it (for `α ≤ δ E_p` Lean reads the square root as `0`), so the hypothesis
`_hα` is kept from the source but not used.

Source: Chathurangika, Peiris, Premadasa and Perera (2026), Theorem 3.4. -/
theorem sqrt_le_vc_of_not_tendsto (_hα : p.δ * p.Ep < p.α) {z : ℝ → ℝ × ℝ}
    (hz : p.IsSolution z) (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2)
    (hP : ¬ Tendsto (fun t => (z t).2) atTop (𝓝 0)) :
    Real.sqrt (p.δ / (p.βv * p.K * (p.α - p.δ * p.Ep))) ≤ p.vc := by
  by_contra hlt
  have hvc := (Real.lt_sqrt p.vc_pos.le).1 (not_le.1 hlt)
  exact hP ((continuous_snd.tendsto p.diseaseFreeEq).comp
    (p.tendsto_diseaseFreeEq (p.δ_mul_Ep_lt_α_of_vc_sq_lt hvc) hvc hz h₀₁ h₀₂))

end Params

end Domains.Biology.Epidemiology.WithinVectorPathogen
