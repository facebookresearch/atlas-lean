/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The wave operator in characteristic coordinates

Let $c > 0$, let $S$ be an open set of the $(x, t)$ plane and let $u$ be a real function that is
twice continuously differentiable on $S$. Put $W(\xi, \eta) = u((\xi + \eta)/2, (\xi - \eta)/(2c))$.
At every point $(x, t)$ of $S$, $u_{tt} - c^2 u_{xx} = -4 c^2 W_{\xi\eta}$, with the right side
evaluated at $(\xi, \eta) = (x + c t, x - c t)$.

## Main results

* `wave_operator_characteristic_coordinates`, in the namespace
  `WantedExt.Analysis.WaveOperatorCharacteristicCoordinatesWanted`: the identity above.
-/

open Filter Topology

namespace WantedExt.Analysis.WaveOperatorCharacteristicCoordinatesWanted

open MathlibExt.Probability.FokkerPlanck (pderiv)

/-- **Wave operator in characteristic coordinates.** Fix a speed $c > 0$ and let $u$ be a real twice
continuously differentiable function on an open set $S$ in the $(x, t)$ plane. Write $\xi = x + c t$
and $\eta = x - c t$, and let $W(\xi, \eta) = u((\xi + \eta)/2, (\xi - \eta)/(2c))$ on the image of
$S$. Then at every point $(x, t)$ in $S$, $u_{tt}(x, t) - c^2 u_{xx}(x, t) = -4 c^2 W_{\xi\eta}(x +
c t, x - c t)$, where subscripts denote partial derivatives.

Sources: Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.4.1, Proposition 2.4.1, (2.4.1)–(2.4.2), p. 53, and the transformed equation (2.4.3), p. 54, https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=63. -/
public theorem wave_operator_characteristic_coordinates
  (c : ℝ) (hc : 0 < c)
  (S : Set (Fin 2 → ℝ)) (hS : IsOpen S)
  (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiffOn ℝ 2 u S)
  (p : Fin 2 → ℝ) (hp : p ∈ S) :
  let W : (Fin 2 → ℝ) → ℝ := fun q => u ![ (q 0 + q 1) / 2, (q 0 - q 1) / (2 * c) ];
  pderiv 1 (fun y => pderiv 1 u y) p - c ^ 2 * pderiv 0 (fun y => pderiv 0 u y) p
    = -4 * c ^ 2 * pderiv 1 (fun y => pderiv 0 W y) ![p 0 + c * p 1, p 0 - c * p 1] := by
  intro W
  have hc0 : c ≠ 0 := hc.ne'
  -- `W` is `u` composed with the linear map `(ξ, η) ↦ ((ξ + η) / 2, (ξ - η) / (2c))`.
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' !![1 / 2, 1 / 2; 1 / (2 * c), -(1 / (2 * c))])
  have hL : ∀ q, L q = ![(q 0 + q 1) / 2, (q 0 - q 1) / (2 * c)] := by
    intro q
    ext i
    fin_cases i
    · simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  have hW : W = u ∘ L := by
    funext q
    simp only [W, Function.comp_apply, hL]
  set q₀ : Fin 2 → ℝ := ![p 0 + c * p 1, p 0 - c * p 1] with hq₀
  have hLq₀ : L q₀ = p := by
    rw [hL]
    ext i
    fin_cases i
    · simp only [q₀, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [q₀, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      ring
  -- The second derivative `D` of `u` at `p` exists and is symmetric.
  have hu2 : ContDiffAt ℝ 2 u p := hu.contDiffAt (hS.mem_nhds hp)
  have hD : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) p) p :=
    ((hu2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  set D := fderiv ℝ (fderiv ℝ u) p with hDdef
  have hsymm : ∀ v w, D v w = D w v := fun v w => (hu2.isSymmSndFDerivAt (by simp)) v w
  have hpp : ∀ i j : Fin 2,
      pderiv j (fun y => pderiv i u y) p = D (Pi.single j 1) (Pi.single i 1) := by
    intro i j
    have h : HasFDerivAt (fun y => fderiv ℝ u y (Pi.single i 1))
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).comp D) p :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : Fin 2 → ℝ)).hasFDerivAt.comp p hD
    simp only [pderiv]
    rw [h.fderiv]
    rfl
  -- Near `q₀`, `W_ξ` is `fderiv ℝ u (L y)` applied to `L e₀`, by the chain rule.
  set a : Fin 2 → ℝ := L (Pi.single 0 1) with ha
  have hev : (fun y => pderiv 0 W y) =ᶠ[𝓝 q₀] fun y => fderiv ℝ u (L y) a := by
    have hopen : L ⁻¹' S ∈ 𝓝 q₀ :=
      (hS.preimage L.continuous).mem_nhds (by simpa [hLq₀] using hp)
    filter_upwards [hopen] with y hy
    have hdu : DifferentiableAt ℝ u (L y) :=
      (hu.contDiffAt (hS.mem_nhds hy)).differentiableAt (by norm_num)
    simp only [pderiv, hW]
    rw [fderiv_comp y hdu L.differentiableAt, L.fderiv]
    rfl
  have hg : HasFDerivAt (fun y => fderiv ℝ u (L y) a)
      (((ContinuousLinearMap.apply ℝ ℝ a).comp D).comp L) q₀ := by
    have h1 : HasFDerivAt (fderiv ℝ u) D (L q₀) := by
      rw [hLq₀]
      exact hD
    exact ((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp (L q₀) h1).comp q₀ L.hasFDerivAt
  have hWxe : pderiv 1 (fun y => pderiv 0 W y) q₀ = D (L (Pi.single 1 1)) a := by
    change fderiv ℝ (fun y => pderiv 0 W y) q₀ (Pi.single 1 1) = _
    rw [hev.fderiv_eq, hg.fderiv]
    rfl
  -- Expand `D (L e₁) (L e₀)` in the standard basis; the mixed terms cancel by symmetry.
  have hL0 : L (Pi.single 0 1) = (1 / 2 : ℝ) • (Pi.single 0 1 : Fin 2 → ℝ) +
      (1 / (2 * c)) • Pi.single 1 1 := by
    rw [hL]
    ext i
    fin_cases i <;> simp
  have hL1 : L (Pi.single 1 1) = (1 / 2 : ℝ) • (Pi.single 0 1 : Fin 2 → ℝ) +
      (-(1 / (2 * c))) • Pi.single 1 1 := by
    rw [hL]
    ext i
    fin_cases i
    · simp
    · simp
      ring
  rw [hWxe, ha, hL0, hL1, hpp, hpp]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  rw [hsymm (Pi.single 1 1) (Pi.single 0 1)]
  field_simp
  ring

end WantedExt.Analysis.WaveOperatorCharacteristicCoordinatesWanted
