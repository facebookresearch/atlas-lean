/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.HerglotzNevanlinna
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The principal square root of a holomorphic self-map of the upper half-plane

For a holomorphic map `F` of the upper half-plane `ℂ₊ = {z | 0 < z.im}` into itself, the principal
square root `G = exp (log F / 2)` takes values in the open first quadrant, so `G` and `I * G` are
again holomorphic maps of `ℂ₊` into itself.

## Main results

* `re_pos_and_im_pos_exp_log_div_two`: for `0 < w.im`, both parts of `exp (log w / 2)` are
  positive.
* `isHerglotzNevanlinna_exp_log_div_two`: for `F` with `IsHerglotzNevanlinna F`, the functions
  `exp (log F / 2)` and `I * exp (log F / 2)` satisfy `IsHerglotzNevanlinna`, and the first takes
  values in the open first quadrant on `ℂ₊`.

## Implementation notes

The logarithm is Mathlib's principal branch `Complex.log`, with imaginary part `arg` in `(-π, π]`.
On `ℂ₊` the argument lies in `(0, π)`, so `exp (log w / 2)` has imaginary exponent `arg w / 2` in
`(0, π / 2)`; and `ℂ₊` lies in the slit plane, where `Complex.log` is differentiable.

## References

* [G. Teschl, *Mathematical Methods in Quantum Mechanics*
  (§3.4) (not read; unverified)][teschl2014mathematical]
-/

open Complex
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

public section

namespace MathlibExt.Analysis.Complex

/-- **The principal square root of a point of the upper half-plane lies in the open first
quadrant.** For $w \in \mathbb{C}$ with $\operatorname{Im} w > 0$, the number
$\exp(\tfrac12 \operatorname{Log} w)$, with the principal logarithm, has positive real and
imaginary parts: its argument $\tfrac12 \arg w$ lies strictly between $0$ and $\pi/2$.

Source: derived here. -/
theorem re_pos_and_im_pos_exp_log_div_two {w : ℂ} (hw : 0 < w.im) :
    0 < (exp (log w / 2)).re ∧ 0 < (exp (log w / 2)).im := by
  have harg0 : 0 < arg w :=
    lt_of_le_of_ne (arg_nonneg_iff.2 hw.le) fun h => hw.ne' (arg_eq_zero_iff.1 h.symm).2
  have hargπ : arg w < Real.pi := arg_lt_pi_iff.2 (Or.inr hw.ne')
  have him : (log w / 2).im = arg w / 2 := by
    rw [div_ofNat_im, log_im]
  rw [exp_re, exp_im, him]
  refine ⟨mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩),
    mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)⟩ <;> linarith [Real.pi_pos]

/-- **Two half-plane maps from the principal square root.** Write
$\mathbb{C}_+ = \{z \in \mathbb{C} : \operatorname{Im} z > 0\}$, and let $F$ be a holomorphic map
of $\mathbb{C}_+$ into itself. Put $G(z) = \exp(\tfrac12 \operatorname{Log} F(z))$ with the
principal logarithm. Then $G$ and $iG$ are holomorphic maps of $\mathbb{C}_+$ into itself, and $G$
takes values in the open first quadrant: $\operatorname{Re} G(z) > 0$ and
$\operatorname{Im} G(z) > 0$ for every $z \in \mathbb{C}_+$.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics* (§3.4, strict upper-half-plane
convention on p. 119, standard logarithm and square-root branches in the example on p. 120, and
the first-quadrant construction in the proof of Corollary 3.29 on p. 127) (not read;
unverified)][teschl2014mathematical]. The proof is derived here. -/
theorem isHerglotzNevanlinna_exp_log_div_two {F : ℂ → ℂ} (hF : IsHerglotzNevanlinna F) :
    IsHerglotzNevanlinna (fun z => exp (log (F z) / 2)) ∧
      IsHerglotzNevanlinna (fun z => I * exp (log (F z) / 2)) ∧
      ∀ z ∈ upperHalfPlaneSet, 0 < (exp (log (F z) / 2)).re ∧ 0 < (exp (log (F z) / 2)).im := by
  obtain ⟨hd, hm⟩ := hF
  have hquad (z : ℂ) (hz : z ∈ upperHalfPlaneSet) :
      0 < (exp (log (F z) / 2)).re ∧ 0 < (exp (log (F z) / 2)).im :=
    re_pos_and_im_pos_exp_log_div_two (hm hz)
  -- On `ℂ₊` the values of `F` avoid the slit, so `G` is complex differentiable there.
  have hG (z : ℂ) (hz : z ∈ upperHalfPlaneSet) :
      DifferentiableAt ℂ (fun z => exp (log (F z) / 2)) z :=
    (((hd.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).clog
      (mem_slitPlane_iff.2 (Or.inr (hm hz).ne'))).div_const 2).cexp
  refine ⟨⟨fun z hz => (hG z hz).differentiableWithinAt, fun z hz => (hquad z hz).2⟩,
    ⟨fun z hz => ((hG z hz).const_mul I).differentiableWithinAt, fun z hz => ?_⟩, hquad⟩
  -- `Im (I * G z) = Re (G z) > 0`.
  simpa only [Set.mem_ofPred_eq, I_mul_im] using (hquad z hz).1

end MathlibExt.Analysis.Complex
