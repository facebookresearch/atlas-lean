/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import MathlibExt.Physics.TwistorIncidenceMemProjTwistorIffTwistorForm

/-! # The real Hermitian twistor form

We prove that `twistorForm` is real, is represented by a Hermitian matrix, has signature
`(2, 2)`, and has bidegree `(1, 1)`. The form and its two spinors, `twistorOmega` and
`twistorPi`, come from `MathlibExt.Physics.TwistorIncidenceMemProjTwistorIffTwistorForm`.
Explicit rational matrices give the congruence and its inverse.

Sources: R. Penrose, *Twistor algebra*, Journal of Mathematical Physics 8 (1967), 345–366;
R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2: Spinor and Twistor Methods in
Space-Time Geometry*, Cambridge University Press, 1986, Chapter 6; S. A. Huggett and K. P. Tod,
*An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994;
M. Atiyah, M. Dunajski and L. J. Mason, *Twistor theory at fifty: from contour integrals to
twistor strings*, Proceedings of the Royal Society A 473 (2017), 20170530, Section 2.1,
eq. (2.7) (the incidence relation); M. Dunajski, *Twistor theory and differential equations*,
Journal of Physics A 42 (2009), 404004, eq. (1.4).
-/

@[expose] public section

namespace WantedExt.Physics
open WantedExt.Physics

open Matrix ComplexConjugate

/-- **The twistor form is a real Hermitian form of signature `(2, 2)` and bidegree `(1, 1)`.**
On twistor space `𝕋 = ℂ⁴`, with `Z = (ω^A, π_{A'})` and `Σ(Z) = ω^A π̄_A + π_{A'} ω̄^{A'}`:
`Σ(Z)` is real and `Σ(Z) = 2 Re(ω^A π̄_A)`; `Σ(Z) = Z^† H Z` for a Hermitian matrix `H` that is
congruent, `S^† H S = diag(1, 1, -1, -1)` with `S` invertible, to the standard form of signature
`(2, 2)`; and `Σ(λ Z) = λ λ̄ Σ(Z)` for `λ ∈ ℂ`.

Sources: R. Penrose, *Twistor algebra*, Journal of Mathematical Physics 8 (1967), 345–366;
R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2: Spinor and Twistor Methods in
Space-Time Geometry*, Cambridge University Press, 1986, Chapter 6; S. A. Huggett and K. P. Tod,
*An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994;
M. Atiyah, M. Dunajski and L. J. Mason, *Twistor theory at fifty: from contour integrals to
twistor strings*, Proceedings of the Royal Society A 473 (2017), 20170530, Section 2.1,
eq. (2.7) (the incidence relation); M. Dunajski, *Twistor theory and differential equations*,
Journal of Physics A 42 (2009), 404004, eq. (1.4). -/
public theorem twistorForm_real_hermitian_bidegree :
    (∀ Z : Fin 4 → ℂ, (twistorForm Z).im = 0 ∧
      twistorForm Z = ((2 * (∑ A : Fin 2, twistorOmega Z A * conj (twistorPi Z A)).re : ℝ) : ℂ)) ∧
    (∃ H : Matrix (Fin 4) (Fin 4) ℂ, H.IsHermitian ∧
      (∀ Z : Fin 4 → ℂ, twistorForm Z = star Z ⬝ᵥ (H *ᵥ Z)) ∧
      ∃ S : Matrix (Fin 4) (Fin 4) ℂ, IsUnit S ∧ Sᴴ * H * S = diagonal ![1, 1, -1, -1]) ∧
    ∀ (c : ℂ) (Z : Fin 4 → ℂ), twistorForm (c • Z) = c * conj c * twistorForm Z := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro Z
    have hpair : twistorForm Z =
        (∑ A : Fin 2, twistorOmega Z A * conj (twistorPi Z A)) +
          conj (∑ A : Fin 2, twistorOmega Z A * conj (twistorPi Z A)) := by
      simp [twistorForm, map_mul, mul_comm]
    have hreal := hpair.trans (Complex.add_conj _)
    exact ⟨by rw [hreal]; exact Complex.ofReal_im _, hreal⟩
  · let H : Matrix (Fin 4) (Fin 4) ℂ :=
      !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
    let S : Matrix (Fin 4) (Fin 4) ℂ :=
      !![1, 0, 1, 0; 0, 1, 0, 1; 1 / 2, 0, -1 / 2, 0; 0, 1 / 2, 0, -1 / 2]
    let T : Matrix (Fin 4) (Fin 4) ℂ :=
      !![1 / 2, 0, 1, 0; 0, 1 / 2, 0, 1; 1 / 2, 0, -1, 0; 0, 1 / 2, 0, -1]
    refine ⟨H, ?_, ?_, S, ?_, ?_⟩
    · apply Matrix.IsHermitian.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [H]
    · intro Z
      simp [twistorForm, twistorOmega, twistorPi, dotProduct, mulVec,
        Fin.sum_univ_succ, H]
      ring
    · apply isUnit_iff_exists.mpr
      refine ⟨T, ?_, ?_⟩ <;>
        ext i j <;> fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_succ, S, T, Matrix.one_apply]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_succ, H, S, conjTranspose_apply,
          Matrix.diagonal_apply, map_ofNat]
  · intro c Z
    simp [twistorForm, twistorOmega, twistorPi, Fin.sum_univ_succ,
      Pi.smul_apply, smul_eq_mul, map_mul]
    ring

end WantedExt.Physics
