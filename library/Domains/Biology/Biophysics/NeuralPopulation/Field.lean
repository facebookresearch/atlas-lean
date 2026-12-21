/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Wilson-Cowan neural population field derivatives

The two-population Wilson-Cowan field with refractory factors,
`E(x, y) = (-x + (1 - rE * x) * fE (hE - wEI * y + wEE * x)) / tauE` and
`I(x, y) = (-y + (1 - rI * y) * fI (hI + wIE * x - wII * y)) / tauI`,
has the exact partial derivatives stated below, including the
`-r * f` contribution from differentiating the refractory factor
`1 - r * x`. At `r = 0` the formulas recover the simplified field.

These are local derivative statements about the declared field only:
no global solution, stability, or trajectory claim is made from a
Jacobian.

## References

* H. R. Wilson and J. D. Cowan, "Excitatory and inhibitory
  interactions in localized populations of model neurons",
  Biophys. J. 12 (1972), 1-24. This module states the normalized
  specialization of the classical refractory factors
  `(kE - rE * x)`, `(kI - rI * y)` with `kE = kI = 1`.
-/

@[expose] public section

namespace MathlibExt.Biology.Biophysics.NeuralPopulation.Field

/-- If the inner map `u` has derivative `d` at `z` and the gain `f` has derivative
`f'` at `u z`, then the refractory self-term `z' ↦ (-z' + (1 - r * z') * f (u z')) / tau`
has derivative `(-1 - r * f (u z) + (1 - r * z) * f' * d) / tau` at `z`. -/
private lemma hasDerivAt_refractory_self {r tau z d f' : ℝ} {f u : ℝ → ℝ}
    (hu : HasDerivAt u d z) (hf : HasDerivAt f f' (u z)) :
    HasDerivAt (fun z' => (-z' + (1 - r * z') * f (u z')) / tau)
      ((-1 - r * f (u z) + (1 - r * z) * f' * d) / tau) z := by
  have h_id : HasDerivAt (fun z' : ℝ => z') 1 z := hasDerivAt_id' z
  have h_neg : HasDerivAt (fun z' : ℝ => -z') (-1) z := h_id.fun_neg
  have h_ref : HasDerivAt (fun z' : ℝ => 1 - r * z') (-r) z := by
    have h := HasDerivAt.const_sub 1 (HasDerivAt.const_mul r h_id)
    convert h using 1
    ring
  have h_comp : HasDerivAt (fun z' => f (u z')) (f' * d) z := hf.comp z hu
  have h_sum := h_neg.fun_add (h_ref.fun_mul h_comp)
  convert h_sum.div_const tau using 1
  ring

/-- If the inner map `u` has derivative `d` at `z` and the gain `f` has derivative
`f'` at `u z`, then for constants `c` and `k` the map `z' ↦ (c + k * f (u z')) / tau`
has derivative `k * f' * d / tau` at `z`. -/
private lemma hasDerivAt_const_add_mul_comp_div {c k tau z d f' : ℝ} {f u : ℝ → ℝ}
    (hu : HasDerivAt u d z) (hf : HasDerivAt f f' (u z)) :
    HasDerivAt (fun z' => (c + k * f (u z')) / tau) (k * f' * d / tau) z := by
  have h_comp : HasDerivAt (fun z' => f (u z')) (f' * d) z := hf.comp z hu
  have h_sum := (hasDerivAt_const z c).fun_add (h_comp.const_mul k)
  convert h_sum.div_const tau using 1
  ring

/-- **Wilson-Cowan field derivatives (E population).** For the field
component `E(x, y) = (-x + (1 - rE * x) * fE (hE - wEI * y + wEE * x)) / tauE`
with gain `fE` differentiable at the E input with derivative `fE'`,
the partial derivatives are
`∂E/∂x = (-1 - rE * fE + (1 - rE * x) * fE' * wEE) / tauE` and
`∂E/∂y = ((1 - rE * x) * fE' * (-wEI)) / tauE`. The `-rE * fE` term
comes from differentiating the refractory factor `1 - rE * x`. In the
model `tauE > 0`; at `tauE = 0` both sides are `0` by the convention
`q / 0 = 0`. -/
theorem rate_field_E_deriv {tauE rE x y hE wEI wEE : ℝ} {fE : ℝ → ℝ} {fE' : ℝ}
    (hfE : HasDerivAt fE fE' (hE - wEI * y + wEE * x)) :
    HasDerivAt (fun x' => (-x' + (1 - rE * x') * fE (hE - wEI * y + wEE * x')) / tauE)
      ((-1 - rE * fE (hE - wEI * y + wEE * x) + (1 - rE * x) * fE' * wEE) / tauE) x ∧
    HasDerivAt (fun y' => (-x + (1 - rE * x) * fE (hE - wEI * y' + wEE * x)) / tauE)
      ((1 - rE * x) * fE' * (-wEI) / tauE) y := by
  constructor
  · have h_inner : HasDerivAt (fun x' : ℝ => hE - wEI * y + wEE * x') wEE x := by
      have h := HasDerivAt.const_add (hE - wEI * y) (HasDerivAt.const_mul wEE (hasDerivAt_id' x))
      convert h using 1
      ring
    exact hasDerivAt_refractory_self h_inner hfE
  · have h_inner : HasDerivAt (fun y' : ℝ => hE - wEI * y' + wEE * x) (-wEI) y := by
      have h := (HasDerivAt.const_sub hE (HasDerivAt.const_mul wEI (hasDerivAt_id' y))).add_const
        (wEE * x)
      convert h using 1
      ring
    exact hasDerivAt_const_add_mul_comp_div h_inner hfE

/-- **Wilson-Cowan field derivatives (I population).** For
`I(x, y) = (-y + (1 - rI * y) * fI (hI + wIE * x - wII * y)) / tauI`
with gain derivative `fI'` at the I input, the partial derivatives are
`∂I/∂y = (-1 - rI * fI + (1 - rI * y) * fI' * (-wII)) / tauI` and
`∂I/∂x = ((1 - rI * y) * fI' * wIE) / tauI`. In the model `tauI > 0`; at
`tauI = 0` both sides are `0` by the convention `q / 0 = 0`. -/
theorem rate_field_I_deriv {tauI rI x y hI wIE wII : ℝ} {fI : ℝ → ℝ} {fI' : ℝ}
    (hfI : HasDerivAt fI fI' (hI + wIE * x - wII * y)) :
    HasDerivAt (fun y' => (-y' + (1 - rI * y') * fI (hI + wIE * x - wII * y')) / tauI)
      ((-1 - rI * fI (hI + wIE * x - wII * y) + (1 - rI * y) * fI' * (-wII)) / tauI) y ∧
    HasDerivAt (fun x' => (-y + (1 - rI * y) * fI (hI + wIE * x' - wII * y)) / tauI)
      ((1 - rI * y) * fI' * wIE / tauI) x := by
  constructor
  · have h_inner : HasDerivAt (fun y' : ℝ => hI + wIE * x - wII * y') (-wII) y := by
      have h := HasDerivAt.const_sub (hI + wIE * x) (HasDerivAt.const_mul wII (hasDerivAt_id' y))
      convert h using 1
      ring
    exact hasDerivAt_refractory_self h_inner hfI
  · have h_inner : HasDerivAt (fun x' : ℝ => hI + wIE * x' - wII * y) wIE x := by
      have h := (HasDerivAt.const_add hI (HasDerivAt.const_mul wIE (hasDerivAt_id' x))).sub_const
        (wII * y)
      convert h using 1
      ring
    exact hasDerivAt_const_add_mul_comp_div h_inner hfI

end MathlibExt.Biology.Biophysics.NeuralPopulation.Field
