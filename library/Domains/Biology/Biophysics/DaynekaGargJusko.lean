/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.IndirectResponse
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.ScalarLinearVariationOfConstants

/-!
# The Dayneka–Garg–Jusko indirect response

The four indirect-response models already have their right-hand sides in `IndirectResponse`.
Each is a scalar linear equation with continuous production and loss coefficients. We extend the
concentration to negative times by its value at zero and use an integrating factor on the whole
real line. This gives the two-sided derivative at zero required by the original specification;
no regularity is needed of the given concentration at negative times.
The original turnover-rate and modulation-strength bounds describe the models but are not needed
for existence once the production and loss coefficients are continuous.
-/

public section

namespace WantedExt.Biology.Biophysics.DaynekaGargJuskoWanted

open Domains.Biology.Biophysics.IndirectResponse
open MathlibExt.Biology.Biophysics.Pharmacodynamics
open MathlibExt.Analysis.ODE
open MeasureTheory

/-- **Solutions of an indirect-response model.**
A function $R : \mathbb{R} \to \mathbb{R}$ is a response for model `m` driven by the concentration
profile $C$, with rates $k_{in}, k_{out}$ and drug-effect parameters
$IC_{50}, SC_{50}, \gamma, I_{\max}, S_{\max}$, when $R(0) = k_{in}/k_{out}$ (the baseline $R_0$)
and at every time $t \ge 0$ it has two-sided derivative
$\mathrm{modelRHS}(m, k_{in}, k_{out}, IC_{50}, SC_{50}, \gamma, I_{\max}, S_{\max}, C(t), R(t))$
(so at $t = 0$ it is also differentiable from the left). -/
@[expose] def IsSolution (m : Model) (C R : ℝ → ℝ)
    (kin kout IC50 SC50 γ Imax Smax : ℝ) : Prop :=
  R 0 = baseline kin kout ∧
    ∀ t, 0 ≤ t →
      HasDerivAt R (modelRHS m kin kout IC50 SC50 γ Imax Smax (C t) (R t)) t

private theorem continuous_modulation {C : ℝ → ℝ} (hC : Continuous C) (hCnn : ∀ t, 0 ≤ C t)
    {K γ : ℝ} (hK : 0 < K) (hγ : 0 < γ) (increment : ℝ) :
    Continuous (fun t => response 1 increment K γ (C t)) := by
  simp only [response_eq]
  have hpow : Continuous (fun t => C t ^ γ) := (Real.continuous_rpow_const hγ.le).comp hC
  have hd (t : ℝ) : 0 < K ^ γ + C t ^ γ :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hK _) (Real.rpow_nonneg (hCnn t) _)
  exact continuous_const.add
    (continuous_const.mul (hpow.div (continuous_const.add hpow) fun t => (hd t).ne'))

-- The first coordinate is production; the second is the coefficient of first-order loss.
private noncomputable def coefficients (m : Model) (kin kout IC50 SC50 γ Imax Smax c : ℝ) : ℝ × ℝ :=
  match m with
  | .I => (kin * inhibFactor Imax IC50 γ c, kout)
  | .II => (kin, kout * inhibFactor Imax IC50 γ c)
  | .III => (kin * stimFactor Smax SC50 γ c, kout)
  | .IV => (kin, kout * stimFactor Smax SC50 γ c)

/-- **Dayneka–Garg–Jusko indirect response.** For a
continuous nonnegative concentration profile `C` on `[0, ∞)`, positive turnover
constants `kin, kout > 0`, potency parameters `IC50, SC50 > 0`, Hill exponent
`γ > 0`, maximal fractional inhibition `Imax ∈ (0, 1]` and maximal fractional
stimulation `Smax > 0`, this gives a response `R` for model `m`, starting
from the baseline `R0 = kin / kout` and satisfying the model ODE at every
`t ≥ 0` (two-sided derivatives, as for the repository's excitable-membrane model;
`R` and `C` are global functions, constrained only on `[0, ∞)`).

The source's Models I–IV use `Imax = 1` and `γ = 1`; `Smax` and `SC50` correspond
to its `Emax` and `EC50`, respectively. The variable Hill exponent and fractional
maximum inhibition are generalizations in this formalization.

The construction uses only the hypotheses on `C`, `IC50`, `SC50` and `γ`, which make
the production and loss coefficients continuous; the model hypotheses `kin, kout > 0`,
`0 < Imax ≤ 1` and `Smax > 0` are retained but are not needed for existence.

Source: [N. L. Dayneka, V. Garg and W. J. Jusko, *Comparison of four basic models of indirect
pharmacodynamic responses* (eqs. (1)–(8))][dayneka1993indirectresponse]. -/
noncomputable def indirectResponse (m : Model) (C : ℝ → ℝ)
    (kin kout IC50 SC50 γ Imax Smax : ℝ)
    (hC : ContinuousOn C (Set.Ici 0))
    (hCnn : ∀ t, 0 ≤ t → 0 ≤ C t)
    (_hkin : 0 < kin) (_hkout : 0 < kout)
    (hIC : 0 < IC50) (hSC : 0 < SC50) (hγ : 0 < γ)
    (_hImax0 : 0 < Imax) (_hImax1 : Imax ≤ 1) (_hSmax : 0 < Smax) :
    { R : ℝ → ℝ // IsSolution m C R kin kout IC50 SC50 γ Imax Smax } := by
  let Cext : ℝ → ℝ := fun t => C (max t 0)
  have hCext : Continuous Cext := hC.comp_continuous (continuous_id.max continuous_const)
    (fun t => le_max_right t 0)
  have hCextnn (t : ℝ) : 0 ≤ Cext t := hCnn _ (le_max_right t 0)
  have hI : Continuous (fun t => inhibFactor Imax IC50 γ (Cext t)) :=
    continuous_modulation hCext hCextnn hIC hγ (-Imax)
  have hS : Continuous (fun t => stimFactor Smax SC50 γ (Cext t)) :=
    continuous_modulation hCext hCextnn hSC hγ Smax
  let c : ℝ → ℝ × ℝ := fun t => coefficients m kin kout IC50 SC50 γ Imax Smax (Cext t)
  have hprod : Continuous (fun t => (c t).1) := by
    cases m
    · exact continuous_const.mul hI
    · exact continuous_const
    · exact continuous_const.mul hS
    · exact continuous_const
  have hloss : Continuous (fun t => (c t).2) := by
    cases m
    · exact continuous_const
    · exact continuous_const.mul hI
    · exact continuous_const
    · exact continuous_const.mul hS
  let r : ℝ → ℝ := fun t => -(c t).2
  let g : ℝ → ℝ := fun t => (c t).1
  let initial := baseline kin kout
  let R := scalarVariationOfConstants r g initial
  have hr : Continuous r := hloss.neg
  have hg : Continuous g := hprod
  have hri : LocallyIntegrable r volume := hr.locallyIntegrable
  have hR : Continuous R := continuous_scalarVariationOfConstants hri hg initial
  have heq (t : ℝ) : R t = initial + ∫ s in (0 : ℝ)..t, (r s * R s + g s) :=
    scalarVariationOfConstants_integral_eq hri hg initial t
  refine ⟨R, ?_, ?_⟩
  · simpa only [intervalIntegral.integral_same, add_zero] using heq 0
  intro t ht
  have hf : Continuous (fun s => r s * R s + g s) := (hr.mul hR).add hg
  have hderiv : HasDerivAt R (r t * R t + g t) t :=
    ((hf.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add initial).congr_of_eventuallyEq
      (Filter.Eventually.of_forall heq)
  have hmodel : r t * R t + g t = modelRHS m kin kout IC50 SC50 γ Imax Smax (C t) (R t) := by
    calc
      _ = (c t).1 - (c t).2 * R t := by dsimp only [r, g]; ring
      _ = _ := by
        have ht' : Cext t = C t := congrArg C (max_eq_left ht)
        dsimp only [c]
        rw [ht']
        cases m <;> rfl
  exact hmodel ▸ hderiv

end WantedExt.Biology.Biophysics.DaynekaGargJuskoWanted
