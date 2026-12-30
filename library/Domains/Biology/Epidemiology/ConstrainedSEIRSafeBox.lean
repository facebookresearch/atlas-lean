/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ConstrainedSEIRControl
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Robust invariance of the safe box in the constrained SEIR model

In the model of `Domains.Biology.Epidemiology.ConstrainedSEIRControl`, the proportions `S`, `E` and
`I` of susceptible, exposed and infectious individuals follow

  `S' = -β S I`,   `E' = β S I - η E`,   `I' = η E - γ I`,

where the contact rate `β(t) ∈ [β_min, β_nom]` and the removal rate `γ(t) ∈ [γ_nom, γ_max]` are
inputs, and the infectious proportion has to respect the hospital capacity, `I ≤ I_max`. The box
`𝕏_M` (`box`) holds the states of `𝕏` (`stateSet`) with `S ≤ γ_nom / β_nom` and
`E ≤ γ_nom I_max / η`. It is safe: whatever admissible input is applied, a trajectory that starts in
the box never leaves it, and `E` and `I` decay exponentially.

## Main results

* `box_robustly_invariant`: under `Params.Valid`, `𝕏_M` lies in the admissible set `𝒜`; and for
  every admissible input, every trajectory from `𝕏_M` stays in `𝕏_M`, respects `I ≤ I_max`,
  satisfies `‖(E(t), I(t))‖ ≤ Γ e^{-κ t} ‖(E(0), I(0))‖` for some `Γ, κ > 0`, and has
  `lim S ≤ γ_nom / β_nom`.

The decay bound refines `IsSolution.exists_exp_decay_of_mem_box`, whose constant is not tied to the
initial state: here the right-hand side is zero when `E(0) = I(0) = 0`, so a trajectory that starts
disease-free in `𝕏_M` stays disease-free.

## References

* [W. Esterhuizen, P. Sauerteig, S. Streif and K. Worthmann, *MPC without Terminal Ingredients
  Tailored to the SEIR Compartmental Epidemic Model* (arXiv:2403.09151v2, Section 2.2, Lemma 1,
  assertion 2)][esterhuizen2024mpc]
-/

public section

open Real Filter
open scoped Topology

namespace Domains.Biology.Epidemiology.ConstrainedSEIRControl

/-- A trajectory that starts in the box with `E(0) = I(0) = 0` keeps `E = I = 0`. The hospital
capacity does not enter the equations, so this is also a trajectory of the model with any capacity
`ε ∈ (0, 1]`. The box of that model contains the initial state too, so `E(t) ≤ γ_nom ε / η` and
`I(t) ≤ ε`; now let `ε → 0`. -/
private theorem IsSolution.eq_zero_of_mem_box {p : Params} {β γ S E I : ℝ → ℝ} (hp : p.Valid)
    (hu : IsAdmissible p β γ) (h : IsSolution p β γ S E I) (hx : (S 0, E 0, I 0) ∈ box p)
    (hE : E 0 = 0) (hI : I 0 = 0) {t : ℝ} (ht : 0 ≤ t) : E t = 0 ∧ I t = 0 := by
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), E t ≤ p.gammaNom * ε / p.eta ∧ I t ≤ ε := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with ε ⟨hε0, hε1⟩
    have hxε : (S 0, E 0, I 0) ∈ box { p with iMax := ε } :=
      ⟨⟨hx.1.1, hx.1.2.1, hx.1.2.2.1, hI.trans_le hε0.le, hx.1.2.2.2.2⟩, hx.2.1,
        hE.trans_le (div_nonneg (mul_nonneg hp.gammaNom_pos.le hε0.le) hp.eta_pos.le)⟩
    have hbox := IsSolution.mem_box (p := { p with iMax := ε })
      ⟨hp.eta_pos, hp.betaMin_pos, hp.betaMin_lt, hp.gammaNom_pos, hp.gammaNom_lt, hε0, hε1⟩
      ⟨hu.measurable_beta, hu.measurable_gamma, hu.beta_mem, hu.gamma_mem⟩
      ⟨h.continuousOn_S, h.continuousOn_E, h.continuousOn_I, h.S_eq, h.E_eq, h.I_eq⟩ hxε ht
    exact ⟨hbox.2.2, hbox.1.2.2.2.1⟩
  have hlim : Tendsto (fun ε => p.gammaNom * ε / p.eta) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨-, ⟨hEt, -⟩, ⟨hIt, -⟩, -⟩ := (h.mem_box hp hu hx ht).1
  exact ⟨le_antisymm (ge_of_tendsto hlim (hε.mono fun _ h => h.1)) hEt,
    le_antisymm (ge_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
      (hε.mono fun _ h => h.2)) hIt⟩

/-- **Robust invariance of the safe box.** Suppose that `0 < η`, `0 < β_min < β_nom`,
`0 < γ_nom < γ_max` and `0 < I_max ≤ 1` (`Params.Valid`). Let `𝕏` be the set of states `(S, E, I)`
with `S, E, I ∈ [0, 1]`, `S + E + I ≤ 1` and `I ≤ I_max`, and let `𝕏_M` be the box of the states of
`𝕏` with `S ≤ γ_nom / β_nom` and `E ≤ γ_nom I_max / η`. An input `(β, γ)` is admissible if `β` and
`γ` are Borel measurable with `β(t) ∈ [β_min, β_nom]` and `γ(t) ∈ [γ_nom, γ_max]` for every `t`.

The box is contained in the admissible set `𝒜`: from each state of `𝕏_M`, some admissible input has
a trajectory that stays in `𝕏` for every `t ≥ 0`. Moreover, for every admissible input `(β, γ)` and
every trajectory `(S, E, I)` under it (`IsSolution`) with `(S(0), E(0), I(0)) ∈ 𝕏_M`:

* `(S(t), E(t), I(t)) ∈ 𝕏_M` for every `t ≥ 0`;
* the hospital capacity is never exceeded: `I(t) ≤ I_max` for every `t ≥ 0`;
* `E` and `I` decay exponentially: there are `Γ > 0` and `κ > 0`, which may depend on the
  trajectory, with `‖(E(t), I(t))‖ ≤ Γ e^{-κ t} ‖(E(0), I(0))‖` for every `t ≥ 0`, where `‖·‖` is
  the Euclidean norm;
* `S(t)` converges as `t → ∞`, and its limit is at most `γ_nom / β_nom`.

Source: [W. Esterhuizen, P. Sauerteig, S. Streif and K. Worthmann, *MPC without Terminal
Ingredients Tailored to the SEIR Compartmental Epidemic Model* (arXiv:2403.09151v2, Section 2.2,
Lemma 1, assertion 2, and the remark after it)][esterhuizen2024mpc]. -/
theorem box_robustly_invariant {p : Params} (hp : p.Valid) :
    box p ⊆ admissibleSet p ∧
      ∀ ⦃β γ S E I : ℝ → ℝ⦄, IsAdmissible p β γ → IsSolution p β γ S E I →
        (S 0, E 0, I 0) ∈ box p →
          (∀ t, 0 ≤ t → (S t, E t, I t) ∈ box p) ∧
          (∀ t, 0 ≤ t → I t ≤ p.iMax) ∧
          (∃ Γ κ : ℝ, 0 < Γ ∧ 0 < κ ∧
            ∀ t, 0 ≤ t → ‖!₂[E t, I t]‖ ≤ Γ * exp (-κ * t) * ‖!₂[E 0, I 0]‖) ∧
          ∃ Sinf, Tendsto S atTop (𝓝 Sinf) ∧ Sinf ≤ p.gammaNom / p.betaNom := by
  refine ⟨box_subset_admissibleSet hp, fun β γ S E I hu h hx =>
    ⟨fun t ht => h.mem_box hp hu hx ht, fun t ht => (h.mem_box hp hu hx ht).1.2.2.2.1, ?_, ?_⟩⟩
  · obtain ⟨C, κ, hκ, hC⟩ := h.exists_exp_decay_of_mem_box hp hu hx
    by_cases h0 : !₂[E 0, I 0] = 0
    · -- from a disease-free state, `E` and `I` stay zero
      have hE : E 0 = 0 := by simpa using congr($h0 0)
      have hI : I 0 = 0 := by simpa using congr($h0 1)
      refine ⟨1, κ, one_pos, hκ, fun t ht => ?_⟩
      obtain ⟨hEt, hIt⟩ := h.eq_zero_of_mem_box hp hu hx hE hI ht
      have ht0 : !₂[E t, I t] = !₂[E 0, I 0] := by rw [hEt, hIt, hE, hI]
      rw [ht0, h0, norm_zero, mul_zero]
    · -- otherwise the norm of the initial state is positive and enters the constant
      have hn : 0 < ‖!₂[E 0, I 0]‖ := norm_pos_iff.2 h0
      refine ⟨max C 1 / ‖!₂[E 0, I 0]‖, κ, by positivity, hκ, fun t ht => ?_⟩
      obtain ⟨-, ⟨hEt, -⟩, ⟨hIt, -⟩, -⟩ := (h.mem_box hp hu hx ht).1
      have hsq : E t ^ 2 + I t ^ 2 ≤ (E t + I t) ^ 2 := by nlinarith [mul_nonneg hEt hIt]
      calc ‖!₂[E t, I t]‖ ≤ E t + I t := by
            rw [EuclideanSpace.norm_eq, sqrt_le_iff]
            exact ⟨add_nonneg hEt hIt, by simpa [Fin.sum_univ_two] using hsq⟩
        _ ≤ C * exp (-κ * t) := hC t ht
        _ ≤ max C 1 * exp (-κ * t) := by gcongr; exact le_max_left _ _
        _ = max C 1 / ‖!₂[E 0, I 0]‖ * exp (-κ * t) * ‖!₂[E 0, I 0]‖ := by field_simp
  · obtain ⟨⟨hS0, -⟩, ⟨hE0, -⟩, ⟨hI0, -⟩, -, hsum⟩ := hx.1
    obtain ⟨Sinf, hlim, -⟩ := h.tendsto hp hu hS0 hE0 hI0 hsum
    exact ⟨Sinf, hlim, h.limit_le_of_mem_box hp hu hx hlim⟩

end Domains.Biology.Epidemiology.ConstrainedSEIRControl
