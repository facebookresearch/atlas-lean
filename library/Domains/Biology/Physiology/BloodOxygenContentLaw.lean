/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Domains.Biology.Physiology.BloodOxygenContent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Oxygen content of blood and Hüfner's constant

The total oxygen content of blood is the sum of hemoglobin-bound oxygen and plasma-dissolved
oxygen:
$$C_{\mathrm{O}_2} = K \cdot \mathrm{Hb} \cdot S + \alpha \cdot P,$$
where $\mathrm{Hb} \ge 0$ is hemoglobin concentration ($\mathrm{g/dL}$), $S \in [0, 1]$ is
oxygen saturation, $P \ge 0$ is oxygen partial pressure ($\mathrm{mmHg}$), $K > 0$ is
Hüfner's oxygen-binding capacity, and $\alpha > 0$ is the plasma solubility coefficient.

This module establishes two general algebraic properties for all real parameters:
- `bloodOxygenContent_eq_affine`: affine dependence in $\mathrm{Hb}$ with slope $K \cdot S$ and
  intercept $\alpha \cdot P$;
- `bloodOxygenContent_injective`: injectivity in $\mathrm{Hb}$ whenever $K \cdot S \ne 0$.

It then deduces the physical-domain statement `blood_oxygen_content` (for $K > 0$, $\alpha > 0$,
$\mathrm{Hb} \ge 0$, $S \in [0, 1]$, $P \ge 0$), including injectivity on $\mathrm{Hb} \ge 0$ when
$S > 0$ and the standard arterial evaluation at $K = 1.39$, $\mathrm{Hb} = 15$, $S = 1$,
$\alpha = 0.00314$, $P = 100$ giving $20.85 + 0.314\ \mathrm{mL/dL}$.
-/

@[expose] public section

namespace WantedExt.Biology.BloodOxygenContentWanted

open Set

/-- **Affine form of blood oxygen content.** For all real numbers $K$, $\mathrm{Hb}$, $S$,
$\alpha$, and $P$, the blood oxygen content is affine in $\mathrm{Hb}$ with slope $K \cdot S$ and
intercept $\alpha \cdot P$:
$$\mathrm{bloodOxygenContent}(K, \mathrm{Hb}, S, \alpha, P) = (K \cdot S) \cdot \mathrm{Hb}
  + \alpha \cdot P.$$

Source: derived here. -/
public theorem bloodOxygenContent_eq_affine (K Hb S α P : ℝ) :
    bloodOxygenContent K Hb S α P = (K * S) * Hb + α * P := by
  simp only [bloodOxygenContent]
  ring

/-- **Injectivity of blood oxygen content in hemoglobin concentration.** For real numbers $K$,
$S$, $\alpha$, and $P$ with $K \cdot S \ne 0$, the map
$h \mapsto \mathrm{bloodOxygenContent}(K, h, S, \alpha, P)$ is injective on $\mathbb{R}$.

Source: derived here. -/
public theorem bloodOxygenContent_injective {K S α P : ℝ} (hKS : K * S ≠ 0) :
    Function.Injective fun h => bloodOxygenContent K h S α P := by
  intro h₁ h₂ heq
  simp only [bloodOxygenContent] at heq
  exact mul_left_cancel₀ hKS (by linarith)

/-- The oxygen content of blood is the sum of the oxygen bound to hemoglobin and the oxygen
dissolved in plasma: for hemoglobin concentration `Hb ≥ 0` (g/dL), oxygen saturation
`S ∈ [0, 1]` and oxygen partial pressure `P ≥ 0` (mmHg), with oxygen-binding capacity `K > 0`
(mL O₂ per g hemoglobin) and solubility coefficient `α > 0` (mL/dL/mmHg),
`bloodOxygenContent K Hb S α P = K * Hb * S + α * P` (mL O₂ per dL of blood). The dissolved
term `α * P` is proportional to the partial pressure, as Henry's law says.

At fixed saturation and partial pressure the content is affine in the hemoglobin
concentration, with slope `K * S` and intercept `α * P`, so at positive saturation distinct
hemoglobin concentrations give distinct contents: saturation alone does not determine content.
The saturation is taken as an input (it comes from the oxygen–hemoglobin dissociation curve,
which is not modeled here).

With Hüfner's constant `K = 1.39` and `α = 0.00314` at 37 °C, at `Hb = 15` g/dL, `S = 1` and
`P = 100` mmHg the bound term is `20.85` mL/dL (which the cited review rounds to about `20`)
and the dissolved term is `0.314` mL/dL (about `0.3`).

Sources: S. Arora and P. Tantia, "Physiology of oxygen transport and its determinants in
intensive care unit", Indian Journal of Critical Care Medicine 23(Suppl 3) (2019), S172–S177,
https://doi.org/10.5005/jp-journals-10071-23246, section "Oxygen Binds to Hemoglobin" under
"Transport of Oxygen in Blood — From Alveoli to the Tissues" (content equation and constants),
with Henry's law for oxygen in blood in "Oxygen Dissolves in Blood" and partial pressure in
"Oxygen in the Atmosphere"; J. G. Betts
et al., Anatomy and Physiology 2e, OpenStax, 2022, Section 22.4, Gas Exchange,
https://openstax.org/books/anatomy-and-physiology-2e/pages/22-4-gas-exchange. -/
public theorem blood_oxygen_content
    {K Hb S α P : ℝ} (hK : 0 < K) (_hα : 0 < α)
    (_hHb : 0 ≤ Hb) (_hS : S ∈ Icc (0 : ℝ) 1) (_hP : 0 ≤ P) :
    bloodOxygenContent K Hb S α P = K * Hb * S + α * P ∧
    (∀ h : ℝ, 0 ≤ h → bloodOxygenContent K h S α P = (K * S) * h + α * P) ∧
    (0 < S → ∀ h₁ h₂ : ℝ, 0 ≤ h₁ → 0 ≤ h₂ →
      bloodOxygenContent K h₁ S α P = bloodOxygenContent K h₂ S α P → h₁ = h₂) ∧
    bloodOxygenContent 1.39 15 1 0.00314 100 = 20.85 + 0.314 ∧
    ((1.39 : ℝ) * 15 * 1 = 20.85 ∧ (0.00314 : ℝ) * 100 = 0.314) := by
  refine ⟨rfl, fun h _ => bloodOxygenContent_eq_affine K h S α P,
    fun hSpos h₁ h₂ _ _ heq => bloodOxygenContent_injective (mul_pos hK hSpos).ne' heq,
    ?_, ⟨by norm_num, by norm_num⟩⟩
  simp only [bloodOxygenContent]
  norm_num

end WantedExt.Biology.BloodOxygenContentWanted
