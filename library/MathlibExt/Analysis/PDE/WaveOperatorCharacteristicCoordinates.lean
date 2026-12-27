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
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Wave operator in characteristic coordinates

For a positive wave speed `c > 0`, the characteristic change of variables
`ξ = x + c t`, `η = x - c t` has inverse `(ξ, η) ↦ ((ξ + η) / 2, (ξ - η) / (2 c))`.
For any `C²` function `u` on an open set `S ⊆ ℝ²`, setting
`W(ξ, η) = u((ξ + η) / 2, (ξ - η) / (2 c))` turns the wave operator into the mixed partial
derivative: `u_tt(x, t) - c² u_xx(x, t) = -4 c² W_{ξη}(x + c t, x - c t)`.

## References

* [V. Ivrii, *Partial Differential Equations*, University of Toronto APM346, §2.4.1,
  Proposition 2.4.1, (2.4.1)–(2.4.2), p. 53, and the transformed equation (2.4.3),
  p. 54][ivrii2021pde].
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE

open MathlibExt.Probability.FokkerPlanck (pderiv)

/-- The characteristic-to-physical map `(ξ, η) ↦ ((ξ + η) / 2, (ξ - η) / (2 * c))` as a
continuous linear map on `ℝ²`. It is the inverse of `(x, t) ↦ (x + c * t, x - c * t)` for
`c ≠ 0`; at `c = 0`, Lean's division gives second coordinate `0`. -/
noncomputable def charToPhysCLM (c : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) where
  toFun q := ![(q 0 + q 1) / 2, (q 0 - q 1) / (2 * c)]
  map_add' q₁ q₂ := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' r q := by
    ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring
  cont := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> fun_prop

@[simp]
theorem charToPhysCLM_apply (c : ℝ) (q : Fin 2 → ℝ) :
    charToPhysCLM c q = ![(q 0 + q 1) / 2, (q 0 - q 1) / (2 * c)] := rfl

private lemma charToPhysCLM_comp_phys {c : ℝ} (hc : c ≠ 0) (p : Fin 2 → ℝ) :
    charToPhysCLM c ![p 0 + c * p 1, p 0 - c * p 1] = p := by
  ext i
  fin_cases i <;> simp
  · field_simp
    ring

private lemma charToPhysCLM_single_zero (c : ℝ) :
    charToPhysCLM c (Pi.single 0 1) =
      (1 / 2 : ℝ) • Pi.single 0 1 + (1 / (2 * c)) • Pi.single 1 1 := by
  ext i
  fin_cases i <;> simp

private lemma charToPhysCLM_single_one (c : ℝ) :
    charToPhysCLM c (Pi.single 1 1) =
      (1 / 2 : ℝ) • Pi.single 0 1 - (1 / (2 * c)) • Pi.single 1 1 := by
  ext i
  fin_cases i <;> simp [neg_div]

private lemma hasFDerivAt_pderiv_of_contDiffAt {u : (Fin 2 → ℝ) → ℝ} {p : Fin 2 → ℝ}
    (hu : ContDiffAt ℝ 2 u p) (i : Fin 2) :
    HasFDerivAt (fun y => pderiv i u y)
      ((fderiv ℝ (fderiv ℝ u) p).flip (Pi.single i 1)) p := by
  have hF : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  simpa [pderiv] using hF.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i (1 : ℝ)) p)

private lemma pderiv_pderiv_eq_sndFDeriv {u : (Fin 2 → ℝ) → ℝ} {p : Fin 2 → ℝ}
    (hu : ContDiffAt ℝ 2 u p) (i j : Fin 2) :
    pderiv j (fun y => pderiv i u y) p =
      fderiv ℝ (fderiv ℝ u) p (Pi.single j 1) (Pi.single i 1) := by
  rw [pderiv, (hasFDerivAt_pderiv_of_contDiffAt hu i).fderiv]
  rfl

/-- General form of the wave-operator identity in characteristic coordinates for any nonzero
speed `c ≠ 0`. This extends the positive-speed identity in [V. Ivrii, *Partial Differential
Equations* (§2.4.1, Proposition 2.4.1, (2.4.1)–(2.4.3), pp. 53–54)][ivrii2021pde] to `c < 0`:
`c` enters the identity through `c ^ 2`, and `charToPhysCLM c` remains invertible for `c ≠ 0`. -/
theorem wave_operator_characteristic_coordinates_ne_zero
    (c : ℝ) (hc : c ≠ 0)
    (S : Set (Fin 2 → ℝ)) (hS : IsOpen S)
    (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiffOn ℝ 2 u S)
    (p : Fin 2 → ℝ) (hp : p ∈ S) :
    let W : (Fin 2 → ℝ) → ℝ := fun q => u ![(q 0 + q 1) / 2, (q 0 - q 1) / (2 * c)]
    pderiv 1 (fun y => pderiv 1 u y) p - c ^ 2 * pderiv 0 (fun y => pderiv 0 u y) p
      = -4 * c ^ 2 * pderiv 1 (fun y => pderiv 0 W y) ![p 0 + c * p 1, p 0 - c * p 1] := by
  intro W
  let L := charToPhysCLM c
  let q₀ : Fin 2 → ℝ := ![p 0 + c * p 1, p 0 - c * p 1]
  have hLq₀ : L q₀ = p := charToPhysCLM_comp_phys hc p
  have hW_eq : W = u ∘ L := rfl
  have hU_open : IsOpen (L ⁻¹' S) := hS.preimage L.continuous
  have hq₀_mem : q₀ ∈ L ⁻¹' S := by simpa [hLq₀] using hp
  have hfirst : ∀ q ∈ L ⁻¹' S,
      pderiv 0 W q =
        (1 / 2 : ℝ) * pderiv 0 u (L q) + (1 / (2 * c)) * pderiv 1 u (L q) := by
    intro q hq
    have hdu : DifferentiableAt ℝ u (L q) :=
      (hu.contDiffAt (hS.mem_nhds hq)).differentiableAt (by norm_num)
    have hcomp : HasFDerivAt W ((fderiv ℝ u (L q)).comp L) q := by
      rw [hW_eq]
      exact hdu.hasFDerivAt.comp q L.hasFDerivAt
    rw [pderiv, hcomp.fderiv, ContinuousLinearMap.comp_apply, charToPhysCLM_single_zero,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rfl
  have hev : (fun q => pderiv 0 W q) =ᶠ[nhds q₀]
      fun q => (1 / 2 : ℝ) * pderiv 0 u (L q) + (1 / (2 * c)) * pderiv 1 u (L q) :=
    Filter.eventuallyEq_of_mem (hU_open.mem_nhds hq₀_mem) hfirst
  have hup : ContDiffAt ℝ 2 u p := hu.contDiffAt (hS.mem_nhds hp)
  have hterm : ∀ i : Fin 2,
      HasFDerivAt (fun q => pderiv i u (L q))
        (((fderiv ℝ (fderiv ℝ u) p).flip (Pi.single i 1)).comp L) q₀ := by
    intro i
    have hd : HasFDerivAt (fun y => pderiv i u y)
        ((fderiv ℝ (fderiv ℝ u) p).flip (Pi.single i 1)) (L q₀) := by
      rw [hLq₀]
      exact hasFDerivAt_pderiv_of_contDiffAt hup i
    exact hd.comp q₀ L.hasFDerivAt
  have hsum := ((hterm 0).const_mul (1 / 2 : ℝ)).fun_add
    ((hterm 1).const_mul (1 / (2 * c)))
  have hWξ := (hsum.congr_of_eventuallyEq hev).fderiv
  have hmixed : pderiv 1 (fun y => pderiv 0 W y) q₀ =
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ u) p (L (Pi.single 1 1)) (Pi.single 0 1) +
        (1 / (2 * c)) * fderiv ℝ (fderiv ℝ u) p (L (Pi.single 1 1)) (Pi.single 1 1) := by
    rw [pderiv, hWξ]
    simp [smul_eq_mul]
  have hsymm : fderiv ℝ (fderiv ℝ u) p (Pi.single 1 1) (Pi.single 0 1) =
      fderiv ℝ (fderiv ℝ u) p (Pi.single 0 1) (Pi.single 1 1) :=
    (hup.isSymmSndFDerivAt (by simp)) (Pi.single 1 1) (Pi.single 0 1)
  have hexpand : ∀ i : Fin 2,
      fderiv ℝ (fderiv ℝ u) p (L (Pi.single 1 1)) (Pi.single i 1) =
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ u) p (Pi.single 0 1) (Pi.single i 1) -
          (1 / (2 * c)) * fderiv ℝ (fderiv ℝ u) p (Pi.single 1 1) (Pi.single i 1) := by
    intro i
    rw [charToPhysCLM_single_one, map_sub, map_smul, map_smul,
      sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  rw [hmixed, hexpand 0, hexpand 1, hsymm,
    pderiv_pderiv_eq_sndFDeriv hup 1 1, pderiv_pderiv_eq_sndFDeriv hup 0 0]
  field_simp
  ring

end MathlibExt.Analysis.PDE

namespace WantedExt.Analysis.WaveOperatorCharacteristicCoordinatesWanted

open MathlibExt.Probability.FokkerPlanck (pderiv)

/-- **Wave operator in characteristic coordinates.** Fix a speed $c > 0$ and let $u$ be a real twice
continuously differentiable function on an open set $S$ in the $(x, t)$ plane. Write $\xi = x + c t$
and $\eta = x - c t$, and let $W(\xi, \eta) = u((\xi + \eta)/2, (\xi - \eta)/(2c))$ on the image of
$S$. Then at every point $(x, t)$ in $S$, $u_{tt}(x, t) - c^2 u_{xx}(x, t) = -4 c^2 W_{\xi\eta}(x +
c t, x - c t)$, where subscripts denote partial derivatives.

Source: [V. Ivrii, *Partial Differential Equations*, University of Toronto APM346, §2.4.1,
Proposition 2.4.1, (2.4.1)–(2.4.2), p. 53, and the transformed equation (2.4.3),
p. 54][ivrii2021pde]. -/
theorem wave_operator_characteristic_coordinates
  (c : ℝ) (hc : 0 < c)
  (S : Set (Fin 2 → ℝ)) (hS : IsOpen S)
  (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiffOn ℝ 2 u S)
  (p : Fin 2 → ℝ) (hp : p ∈ S) :
  let W : (Fin 2 → ℝ) → ℝ := fun q => u ![ (q 0 + q 1) / 2, (q 0 - q 1) / (2 * c) ];
  pderiv 1 (fun y => pderiv 1 u y) p - c ^ 2 * pderiv 0 (fun y => pderiv 0 u y) p
    = -4 * c ^ 2 * pderiv 1 (fun y => pderiv 0 W y) ![p 0 + c * p 1, p 0 - c * p 1] :=
  MathlibExt.Analysis.PDE.wave_operator_characteristic_coordinates_ne_zero
    c hc.ne' S hS u hu p hp

end WantedExt.Analysis.WaveOperatorCharacteristicCoordinatesWanted
