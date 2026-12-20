/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Steady-state central-core countercurrent model of the loop of Henle -/

@[expose] public section

namespace WantedExt.Biology.HenleCentralCoreWanted

/-- **Steady-state central-core countercurrent conditions.**
On medullary depth `[0, L]`, increasing from the cortex (`x = 0`) to the papillary
tip (`x = L`), compartments `0, 1, 2, 3` are the descending limb, ascending limb,
collecting duct and vascular-interstitial core, and tubes `0, 1, 2` are the first
three compartments. `Fv i x`, `Fs i x` and `c i x` are the signed axial volume flow,
advective solute flux and osmolality of compartment `i`; `Jv i x` and `Js i x` are
the transmural water and solute fluxes of tube `i`, positive outward from the tube
into the core. The conditions are: `L > 0` and `c₀ > 0`; for every `x` in `[0, L]`,
`Fv 0 x > 0`, `Fv 1 x < 0` and `Fv 2 x ≥ 0`, and, for every compartment `i`,
`c i x > 0` and `Fs i x = Fv i x * c i x`; for every tube `i`,
`d(Fv i)/dx = -Jv i x` and `d(Fs i)/dx = -Js i x`, and for the core
`d(Fv 3)/dx = Jv 0 x + Jv 1 x + Jv 2 x` and `d(Fs 3)/dx = Js 0 x + Js 1 x + Js 2 x`,
derivatives taken within `[0, L]` (one-sided at the endpoints); at the tip,
`Fv 1 L = -Fv 0 L`, `c 1 L = c 0 L`, `Fv 3 L = 0` and `Fs 3 L = 0`; at the cortex,
`Fv 0 0 > 0`, `Fv 2 0 ≥ 0` and `c 0 0 = c 2 0 = c 3 0 = c₀`. -/
def SteadyStateCentralCore (L c₀ : ℝ)
    (Fv Fs c : Fin 4 → ℝ → ℝ) (Jv Js : Fin 3 → ℝ → ℝ) : Prop :=
  0 < L ∧
  0 < c₀ ∧
  (∀ x ∈ Set.Icc 0 L, 0 < Fv 0 x ∧ Fv 1 x < 0 ∧ 0 ≤ Fv 2 x) ∧
  (∀ i : Fin 4, ∀ x ∈ Set.Icc 0 L, 0 < c i x) ∧
  (∀ i : Fin 4, ∀ x ∈ Set.Icc 0 L, Fs i x = Fv i x * c i x) ∧
  (∀ i : Fin 3, ∀ x ∈ Set.Icc 0 L,
    HasDerivWithinAt (Fv i.castSucc) (-Jv i x) (Set.Icc 0 L) x) ∧
  (∀ i : Fin 3, ∀ x ∈ Set.Icc 0 L,
    HasDerivWithinAt (Fs i.castSucc) (-Js i x) (Set.Icc 0 L) x) ∧
  (∀ x ∈ Set.Icc 0 L,
    HasDerivWithinAt (Fv 3) (Jv 0 x + Jv 1 x + Jv 2 x) (Set.Icc 0 L) x) ∧
  (∀ x ∈ Set.Icc 0 L,
    HasDerivWithinAt (Fs 3) (Js 0 x + Js 1 x + Js 2 x) (Set.Icc 0 L) x) ∧
  Fv 1 L = -Fv 0 L ∧
  c 1 L = c 0 L ∧
  Fv 3 L = 0 ∧
  Fs 3 L = 0 ∧
  0 < Fv 0 0 ∧
  0 ≤ Fv 2 0 ∧
  c 0 0 = c₀ ∧
  c 2 0 = c₀ ∧
  c 3 0 = c₀

/-- **Water-equilibrated regime of the central-core model.**
The extra conditions of the idealized water-equilibrated regime on medullary depth
`[0, L]`, with the compartment and tube indices of the steady-state central-core
conditions: for every `x` in `[0, L]`, `Jv 1 x = 0` (a water-impermeable ascending
limb) and `Js 1 x ≥ 0` (outward solute transport from it); there is `F₂ > 0` with
`-Fv 1 x = F₂` for every such `x` (a constant positive ascending flow magnitude); and
`c 0 x = c 2 x = c 3 x > 0` for every such `x` (one positive osmolality shared by the
descending limb, collecting duct and core). -/
def WaterEquilibrated (L : ℝ)
    (Fv c : Fin 4 → ℝ → ℝ) (Jv Js : Fin 3 → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc 0 L, Jv 1 x = 0) ∧
  (∃ F₂ : ℝ, 0 < F₂ ∧ ∀ x ∈ Set.Icc 0 L, F₂ = -Fv 1 x) ∧
  (∀ x ∈ Set.Icc 0 L, 0 ≤ Js 1 x) ∧
  (∃ common : ℝ → ℝ, ∀ x ∈ Set.Icc 0 L,
    0 < common x ∧ c 0 x = common x ∧ c 2 x = common x ∧ c 3 x = common x)

/-- Specify Stephenson's steady-state central-core countercurrent model and its
idealized water-equilibrated regime. The missing data are two predicates on the
supplied profiles: `model.1` is exactly the general model, and `model.2` is exactly
its water-equilibrated refinement. This specifies admissibility, without asserting
existence or uniqueness of profiles. The core is closed at the papillary tip;
the loop turns continuously there; cortical inflows share positive osmolality `c₀`.
Interval-relative derivatives express the balance equations on `[0, L]`.

Source: J. L. Stephenson, "Concentration of urine in a central core model of the
renal counterflow system", Kidney International 2(2) (1972), 85–94,
https://doi.org/10.1038/ki.1972.75.

Source: A. T. Layton and A. Edwards, Mathematical Modeling in Renal Physiology,
Springer (2014), Chapter 3, "Urine Concentration", pp. 43–61,
https://doi.org/10.1007/978-3-642-27367-4_3. -/
public def_wanted central_core_countercurrent_model (L c₀ : ℝ)
    (Fv Fs c : Fin 4 → ℝ → ℝ) (Jv Js : Fin 3 → ℝ → ℝ) :
    { model : Prop × Prop //
      (model.1 ↔ SteadyStateCentralCore L c₀ Fv Fs c Jv Js) ∧
      (model.2 ↔ model.1 ∧ WaterEquilibrated L Fv c Jv Js) }

end WantedExt.Biology.HenleCentralCoreWanted
