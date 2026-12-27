/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.ODE.Basic
public import MathlibExt.Analysis.ODE.ControlAffineAveraging

/-!
# Series tests for structural identifiability

Compare two parameter values on every common observation interval, without requiring
solutions on the whole half-line. A single smooth input can suffice for the Taylor test;
indistinguishability means equality of responses for *every* smooth input.

## References

* [O.-T. Chis, J. R. Banga and E. Balsa-Canto, *Structural Identifiability of Systems Biology
  Models: A Critical Comparison of Methods* (Methods, pp. 2–3)][chis2011structural].
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace SystemsBiology

/-- **Analytic input-affine model.** The parameter domain `Θ` is open and connected in `ℝ^q`.
The initial state `x₀` is analytic on `Θ`. The drift `f`, the `m` input fields `g i` and the
observation map `h` are jointly analytic in the parameter and state on `Θ × ℝ^n`. The fields
are `ℝ^n`-valued and the observation is `ℝ^p`-valued. Values outside `Θ` are unrestricted.
The initial time is zero. Analyticity of `x₀` is the convention of the series-tests page;
the paper specifies parameter dependence of `x₀` without explicitly requiring analyticity.

Source: [Chis, Banga and Balsa-Canto (p. 2, Eq. (1) and discussion)][chis2011structural]. -/
structure InputAffineModel (n m p q : ℕ) where
  /-- The domain of possible parameter vectors in `ℝ^q`.

  Source: [Chis et al. (p. 2, after Eq. (1))][chis2011structural]. -/
  Θ : Set (Fin q → ℝ)
  /-- The parameter domain is open.

  Source: [Chis et al. (p. 2, after Eq. (1))][chis2011structural]. -/
  isOpen : IsOpen Θ
  /-- The parameter domain is connected and nonempty.

  Source: [Chis et al. (p. 2, after Eq. (1))][chis2011structural]. -/
  isConnected : IsConnected Θ
  /-- The state in `ℝ^n` at time zero for a given parameter.

  Source: [Chis et al. (p. 2, Eq. (1))][chis2011structural]. -/
  x₀ : (Fin q → ℝ) → Fin n → ℝ
  /-- The state derivative at a parameter and state with all inputs zero.

  Source: [Chis et al. (p. 2, Eq. (1))][chis2011structural]. -/
  f : (Fin q → ℝ) → (Fin n → ℝ) → Fin n → ℝ
  /-- The vector multiplying input coordinate `i` in the state derivative at `θ, x` is `g θ i x`.

  Source: [Chis et al. (p. 2, Eq. (1))][chis2011structural]. -/
  g : (Fin q → ℝ) → Fin m → (Fin n → ℝ) → Fin n → ℝ
  /-- The output vector in `ℝ^p` as a function of parameter and state.

  Source: [Chis et al. (p. 2, Eq. (1))][chis2011structural]. -/
  h : (Fin q → ℝ) → (Fin n → ℝ) → Fin p → ℝ
  /-- The initial state is analytic at each parameter in `Θ`.

  Source: ATLAS, *Taylor-series and generating-series tests for structural identifiability*
  (Setting), taking the initial map in [Chis et al. (p. 2, Eq. (1))][chis2011structural]
  to be analytic. -/
  analytic_x₀ : AnalyticOnNhd ℝ x₀ Θ
  /-- The drift is jointly analytic on `Θ × ℝ^n`.

  Source: [Chis et al. (p. 2, after Eq. (1))][chis2011structural]. -/
  analytic_f : AnalyticOnNhd ℝ (Function.uncurry f) (Θ ×ˢ univ)
  /-- Each input field is jointly analytic on `Θ × ℝ^n`.

  Source: [Chis et al. (p. 2, after Eq. (1))][chis2011structural]. -/
  analytic_g : ∀ i, AnalyticOnNhd ℝ (fun z => g z.1 i z.2) (Θ ×ˢ univ)
  /-- The observation map is jointly analytic on `Θ × ℝ^n`.

  Source: [Chis et al. (p. 2, after Eq. (1))][chis2011structural]. -/
  analytic_h : AnalyticOnNhd ℝ (Function.uncurry h) (Θ ×ˢ univ)

namespace InputAffineModel

variable {n m p q : ℕ} (M : InputAffineModel n m p q)
variable (u : {u : ℝ → Fin m → ℝ // ContDiff ℝ ∞ u})

/-- For a smooth input `u : ℝ → ℝ^m` and `θ ∈ Θ`, `y` is a response on `[0,T]` if `T > 0`
and there is a state curve `x` starting at `x₀(θ)` with derivative
`f(θ,x(t)) + ∑ i, uᵢ(t) • gᵢ(θ,x(t))` and readout `y(t) = h(θ,x(t))` throughout this
interval. Endpoint derivatives are one-sided. State and output are unrestricted elsewhere.

Source: [Chis, Banga and Balsa-Canto (p. 2, Eq. (1))][chis2011structural]. -/
def IsResponse (θ : M.Θ) (T : ℝ) (y : ℝ → Fin p → ℝ) : Prop :=
  0 < T ∧ ∃ x : ℝ → Fin n → ℝ, x 0 = M.x₀ θ ∧
    IsIntegralCurveOn x (MathlibExt.Analysis.ODE.ControlAffineAveraging.field
      (M.f θ) (M.g θ) (fun i t => u.val t i)) (Icc 0 T) ∧ EqOn y (M.h θ ∘ x) (Icc 0 T)

/-- At parameters `θ, θ' ∈ Θ`, every pair of responses to the same smooth input `u` on any
common interval `[0,T]` of positive length agrees everywhere on that interval.

Source: [Chis, Banga and Balsa-Canto (p. 2, Eqs. (1)–(3))][chis2011structural]. -/
def SameResponse (θ θ' : M.Θ) : Prop :=
  ∀ T y y', M.IsResponse u θ T y → M.IsResponse u θ' T y' → EqOn y y' (Icc 0 T)

/-- At `θ, θ' ∈ Θ` the Taylor data through order `K` for smooth input `u` agree if, for
every pair of responses on each common interval `[0,T]` of positive length, their right
output derivatives at zero agree in all components at orders `0,…,K`. Order zero is the
initial output; there is no factorial divisor.

Source: [Chis, Banga and Balsa-Canto (p. 3, Eqs. (6)–(8))][chis2011structural]. -/
def SameTaylorThrough (K : ℕ) (θ θ' : M.Θ) : Prop :=
  ∀ T y y', M.IsResponse u θ T y → M.IsResponse u θ' T y' → ∀ k : Fin (K + 1),
    iteratedDerivWithin k.val y (Icc 0 T) 0 = iteratedDerivWithin k.val y' (Icc 0 T) 0

/-- **Global structural identifiability at `θ`.** Every `θ' ∈ Θ` giving identical responses
on all common observation intervals for every smooth input equals `θ`. This is the pointwise
condition for the whole vector, before any almost-everywhere quantifier.

Source: [Chis, Banga and Balsa-Canto (p. 2, Eqs. (2) and (5))][chis2011structural]. -/
def GloballyIdentifiableAt (θ : M.Θ) : Prop :=
  ∀ θ' : M.Θ, (∀ v, M.SameResponse v θ θ') → θ' = θ

/-- **Local structural identifiability at `θ`.** In some neighbourhood of `θ` in `Θ`, every
`θ'` giving identical responses on all common observation intervals for every smooth input
equals `θ`. Only the fiber of this particular parameter is tested.

Source: [Chis, Banga and Balsa-Canto (p. 2, Eqs. (3) and (5))][chis2011structural]. -/
def LocallyIdentifiableAt (θ : M.Θ) : Prop :=
  ∀ᶠ θ' in 𝓝 θ, (∀ v, M.SameResponse v θ θ') → θ' = θ

/-- **Finite Taylor tests.** Fix a smooth input `u`, an order `K` and `θ ∈ Θ`. If matching
all right output derivatives at zero through `K` for this input forces `θ' = θ` throughout
`Θ`, then `θ` is globally identifiable. If it forces equality in a neighbourhood of `θ`, then
`θ` is locally identifiable. Neither implication requires convergence of the Taylor series.

Source: [Chis, Banga and Balsa-Canto (pp. 2–3, Eqs. (2)–(3), (5)–(8))][chis2011structural];
the neighbourhood form and the use of any cutoff (including zero), rather than the least
positive successful order in Eq. (8), are derived here. -/
theorem taylor_tests (K : ℕ) (θ : M.Θ) :
    ((∀ θ' : M.Θ, M.SameTaylorThrough u K θ θ' → θ' = θ) → M.GloballyIdentifiableAt θ) ∧
    ((∀ᶠ θ' in 𝓝 θ, M.SameTaylorThrough u K θ θ' → θ' = θ) → M.LocallyIdentifiableAt θ) := by
  have agree (θ' : M.Θ) (h : ∀ v, M.SameResponse v θ θ') : M.SameTaylorThrough u K θ θ' := by
    intro T y y' hy hy' k
    exact iteratedDerivWithin_congr (n := k.val) (h u T y y' hy hy') (left_mem_Icc.mpr hy.1.le)
  exact ⟨fun h θ' heq => h θ' (agree θ' heq),
    fun h => h.mono fun θ' hθ' heq => hθ' (agree θ' heq)⟩

/-- **Generating-series coefficient.** A word lists fields from the outermost Lie derivative
to the innermost: `none` is the drift and `some i` the field of input `i`. Starting with
`h(θ,·)`, process the word from right to left, replacing `a` by `x ↦ Da(x) F(x)` for the
indicated field `F` at `θ`. Evaluate at `x₀(θ)`, so the empty word gives the initial output.
The ambient parameter argument allows differentiation on the open domain `Θ`; outside `Θ`
the formula uses the supplied maps and a missing Fréchet derivative is zero.

Source: [Chis, Banga and Balsa-Canto (p. 3, Generating series approach,
Eq. (9))][chis2011structural]. -/
noncomputable def generatingCoeff (θ : Fin q → ℝ) (w : List (Option (Fin m))) : Fin p → ℝ :=
  (w.foldr (fun i a x => fderiv ℝ a x (i.elim (M.f θ) (M.g θ) x)) (M.h θ)) (M.x₀ θ)

/-- A finite vector of scalar generating-series coefficients at `θ`. Row `i` selects the
component `(rows i).2` of the iterated Lie derivative for the word `(rows i).1`, evaluated
at the initial state. The indexing allows a repeated row and the empty selection.

Source: [Chis, Banga and Balsa-Canto (p. 3, Eq. (9) and
Identifiability tableaus)][chis2011structural]. -/
noncomputable def seriesRows {r : ℕ} (rows : Fin r → List (Option (Fin m)) × Fin p)
    (θ : Fin q → ℝ) : Fin r → ℝ :=
  fun i => M.generatingCoeff θ (rows i).1 (rows i).2

end InputAffineModel
end SystemsBiology
