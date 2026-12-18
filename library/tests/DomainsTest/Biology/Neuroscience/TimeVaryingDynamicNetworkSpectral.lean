/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# Tests for piecewise-constant spectral dynamics

The non-identity triangular basis mixes the active and constant modes in the first region.
The additional examples check conjugated propagation, this mixed expansion and inverse
projection onto the active coordinate. The active eigenvalue changes from `1 + i` to
`-1 + 2i` at time `1`; the second mode
is constant and nonzero. The examples exercise both segment endpoints, the
active-mode expansion, the accumulated exponential, both scalar equations, continuity
and both logarithmic slopes. Private fixtures are
`DomainsTest.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.amplitude`,
`DomainsTest.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.trajectory`,
`DomainsTest.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.switches`,
`DomainsTest.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.eigenvalues`,
`DomainsTest.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.amplitude_continuous`,
`DomainsTest.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.amplitude_deriv`,
`DomainsTest.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.trajectory_deriv`,
`DomainsTest.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.certificate`,
`DomainsTest.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.sum_first`, and
`DomainsTest.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.sum_last`.
The mixed-basis fixtures are
`DomainsTest.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.basis`,
`DomainsTest.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.basisInv`,
`DomainsTest.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.basis_mul_basisInv`,
`DomainsTest.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.basisInv_mul_basis`,
`DomainsTest.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.mixedTrajectory`,
`DomainsTest.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.mixedTrajectory_deriv`,
`DomainsTest.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral.mixedCertificate`.

## References

Sources: F. Jiang, H. Jin, Y. Gao, X. Xie, J. Cummings, A. Raj, S. Nagarajan,
"Time-varying dynamic network model for dynamic resting state functional connectivity in
fMRI and MEG imaging", NeuroImage 254 (2022) 119131, §§2.1–2.2 and 2.3.4, Eqs. (1)–(3) and (5),
and Eq. (7) in the proof of Proposition 1 (Appendix E.2),
https://doi.org/10.1016/j.neuroimage.2022.119131.
-/

@[expose] public section

namespace DomainsTest.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral

open scoped Matrix Topology
open Domains.Biology.Neuroscience.TimeVaryingDynamicNetwork

private noncomputable def amplitude (t : ℝ) : ℂ :=
  if t ≤ 1 then Complex.exp ((1 + Complex.I) * (t : ℂ))
  else Complex.exp ((1 + Complex.I) + (-1 + 2 * Complex.I) * ((t - 1 : ℝ) : ℂ))

private noncomputable def trajectory (t : ℝ) : Fin 2 → ℂ := ![amplitude t, 1]

private def switches (k : Fin 3) : ℝ := k.val

private noncomputable def eigenvalues : Fin 2 → Fin 2 → ℂ :=
  ![![1 + Complex.I, 0], ![-1 + 2 * Complex.I, 0]]

private theorem amplitude_continuous : Continuous amplitude := by
  apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
  intro t ht
  simp only [id_eq] at ht
  subst t
  simp

private theorem amplitude_deriv (k : Fin 2) (t : ℝ)
    (hl : switches k.castSucc < t) (hu : t < switches k.succ) :
    HasDerivAt amplitude (eigenvalues k 0 * amplitude t) t := by
  fin_cases k
  · have ht : t < 1 := by simpa [switches] using hu
    have h := ((hasDerivAt_id t).ofReal_comp.const_mul (1 + Complex.I)).cexp
    have he : amplitude =ᶠ[𝓝 t] (fun s : ℝ => Complex.exp ((1 + Complex.I) * (s : ℂ))) := by
      filter_upwards [gt_mem_nhds ht] with s hs
      simp [amplitude, hs.le]
    simpa [eigenvalues, mul_comm, he.eq_of_nhds] using
      h.congr_of_eventuallyEq he
  · have ht : 1 < t := by simpa [switches] using hl
    have h := (((hasDerivAt_id t).sub_const 1).ofReal_comp.const_mul
      (-1 + 2 * Complex.I)).const_add (1 + Complex.I)
    have he : amplitude =ᶠ[𝓝 t] (fun s : ℝ =>
        Complex.exp ((1 + Complex.I) + (-1 + 2 * Complex.I) * ((s - 1 : ℝ) : ℂ))) := by
      filter_upwards [lt_mem_nhds ht] with s hs
      simp [amplitude, not_le.mpr hs]
    simpa [eigenvalues, mul_comm, he.eq_of_nhds] using h.cexp.congr_of_eventuallyEq he

private theorem trajectory_deriv (k : Fin 2) (t : ℝ)
    (hl : switches k.castSucc < t) (hu : t < switches k.succ) :
    HasDerivAt trajectory (segMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 (eigenvalues k) *ᵥ
      trajectory t) t := by
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · simpa [trajectory, segMatrix, Matrix.mulVec_diagonal] using amplitude_deriv k t hl hu
  · fin_cases k <;> simpa [trajectory, segMatrix, Matrix.mulVec_diagonal, eigenvalues] using
      (hasDerivAt_const t (1 : ℂ))

private abbrev certificate :=
  WantedExt.Biology.TimeVaryingDynamicNetworkWanted.spectral_solution
    (d := 2) (r := 1) (S := 2) (by decide) (by decide) 2 (by norm_num)
    switches (by simp [switches]) (by norm_num [switches, Fin.last])
    (by intro a b hab; exact Nat.cast_lt.mpr hab)
    (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 (by simp) (by simp) eigenvalues
    (by
      intro k hk he
      fin_cases k
      · have h := congrFun he 0
        have hr := congrArg Complex.re h
        norm_num [eigenvalues] at hr
      · simp at hk)
    (by
      intro k j hj
      fin_cases j
      · simp at hj
      · fin_cases k <;> rfl)
    trajectory trajectory_deriv (by
      apply continuous_pi
      intro j
      fin_cases j
      · exact amplitude_continuous
      · exact continuous_const)

example : trajectory 1 = Matrix.diagonal (fun j => Complex.exp (eigenvalues 0 j)) *ᵥ
    trajectory 0 := by
  simpa [switches] using certificate.1 0 1 (by norm_num [switches]) (by norm_num [switches])

example : trajectory 2 = Matrix.diagonal (fun j => Complex.exp (eigenvalues 1 j)) *ᵥ
    trajectory 1 := by
  simpa [switches, show (2 - 1 : ℂ) = 1 by norm_num] using
    certificate.1 1 2 (by norm_num [switches]) (by norm_num [switches])

private theorem sum_first {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    (∑ j : { j : Fin 2 // j.val < 1 }, f j.val) = f 0 := by
  classical
  have h := (Finset.sum_subtype (F := inferInstance)
    (p := fun j : Fin 2 => j.val < 1)
    (Finset.univ.filter (fun j : Fin 2 => j.val < 1))
    (by simp) f).symm
  rw [Finset.sum_filter] at h
  simpa [Fin.sum_univ_two] using h

private theorem sum_last {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    (∑ j : { j : Fin 2 // 1 ≤ j.val }, f j.val) = f 1 := by
  classical
  have h := (Finset.sum_subtype (F := inferInstance)
    (p := fun j : Fin 2 => 1 ≤ j.val)
    (Finset.univ.filter (fun j : Fin 2 => 1 ≤ j.val))
    (by simp) f).symm
  rw [Finset.sum_filter] at h
  simpa [Fin.sum_univ_two] using h

example (k : Fin 2) (t : ℝ) (hl : switches k.castSucc < t) (hu : t ≤ switches k.succ) :
    trajectory t 1 = trajectory (switches k.castSucc) 1 := by
  have h := certificate.2.1 k t 1 hl hu
  rw [sum_first (fun j : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 j *
    Complex.exp (((growthRate eigenvalues k j : ℂ) +
      2 * (Real.pi : ℂ) * (oscFreq eigenvalues k j : ℂ) * Complex.I) *
      ((t - switches k.castSucc) : ℂ)) * (1 *ᵥ trajectory (switches k.castSucc)) j),
    sum_last (fun j : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 j *
      (1 *ᵥ trajectory (switches k.castSucc)) j)] at h
  simpa [Matrix.one_apply] using h

example (k : Fin 2) (t : ℝ) (hl : switches k.castSucc < t) (hu : t ≤ switches k.succ) :
    trajectory t 0 = Complex.exp (eigenvalues k 0 * ((t - switches k.castSucc) : ℂ)) *
      trajectory (switches k.castSucc) 0 := by
  have h := certificate.2.1 k t 0 hl hu
  rw [sum_first (fun j : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 j *
    Complex.exp (((growthRate eigenvalues k j : ℂ) +
      2 * (Real.pi : ℂ) * (oscFreq eigenvalues k j : ℂ) * Complex.I) *
      ((t - switches k.castSucc) : ℂ)) * (1 *ᵥ trajectory (switches k.castSucc)) j),
    sum_last (fun j : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 j *
      (1 *ᵥ trajectory (switches k.castSucc)) j)] at h
  simpa [Matrix.one_apply, growthRate_add_oscFreq] using h

example : trajectory 2 = NormedSpace.exp
    (segMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 (eigenvalues 0) +
      segMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 (eigenvalues 1)) *ᵥ trajectory 0 := by
  have h := certificate.2.2.1 1 2 (by norm_num [switches]) (by norm_num [switches])
  have hs : (∑ l : { l : Fin 2 // l.val < (1 : Fin 2).val },
      ((switches l.val.succ - switches l.val.castSucc : ℝ) : ℂ) •
        segMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 (eigenvalues l.val)) =
      segMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 (eigenvalues 0) := by
    simpa [switches] using sum_first (fun l : Fin 2 =>
      ((switches l.succ - switches l.castSucc : ℝ) : ℂ) •
        segMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 (eigenvalues l))
  rw [hs] at h
  simpa [switches, show (2 - 1 : ℂ) = 1 by norm_num] using h

example : HasDerivAt (fun t => modeCoords (by decide : 1 ≤ 2) 1 trajectory t 0)
    ((1 + Complex.I) * modeCoords (by decide : 1 ≤ 2) 1 trajectory (1 / 2) 0) (1 / 2) := by
  simpa [eigenvalues] using certificate.2.2.2.1 0 0 (1 / 2)
    (by norm_num [switches]) (by norm_num [switches])

example : HasDerivAt (fun t => modeCoords (by decide : 1 ≤ 2) 1 trajectory t 0)
    ((-1 + 2 * Complex.I) * modeCoords (by decide : 1 ≤ 2) 1 trajectory (3 / 2) 0) (3 / 2) := by
  simpa [eigenvalues] using certificate.2.2.2.1 1 0 (3 / 2)
    (by norm_num [switches]) (by norm_num [switches])

example : Continuous (modeCoords (by decide : 1 ≤ 2) 1 trajectory) :=
  certificate.2.2.2.2.1

example : HasDerivAt (fun t => Real.log ‖modeCoords (by decide : 1 ≤ 2) 1 trajectory t 0‖)
    1 (1 / 2) := by
  simpa [eigenvalues] using certificate.2.2.2.2.2 0
    (by simp [modeCoords, trajectory, amplitude]) 0 (1 / 2)
    (by norm_num [switches]) (by norm_num [switches])

example : HasDerivAt (fun t => Real.log ‖modeCoords (by decide : 1 ≤ 2) 1 trajectory t 0‖)
    (-1) (3 / 2) := by
  simpa [eigenvalues] using certificate.2.2.2.2.2 0
    (by simp [modeCoords, trajectory, amplitude]) 1 (3 / 2)
    (by norm_num [switches]) (by norm_num [switches])

private def basis : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]

private def basisInv : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; 0, 1]

private theorem basis_mul_basisInv : basis * basisInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [basis, basisInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem basisInv_mul_basis : basisInv * basis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [basis, basisInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private noncomputable def mixedTrajectory (t : ℝ) : Fin 2 → ℂ := basis *ᵥ trajectory t

private theorem mixedTrajectory_deriv (k : Fin 2) (t : ℝ)
    (hl : switches k.castSucc < t) (hu : t < switches k.succ) :
    HasDerivAt mixedTrajectory (segMatrix basis basisInv (eigenvalues k) *ᵥ
      mixedTrajectory t) t := by
  have hd := trajectory_deriv k t hl hu
  apply hasDerivAt_pi.mpr
  intro j
  have hj (i : Fin 2) :=
    (ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t hd
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hj i).const_mul (basis j i))
  change HasDerivAt (fun s => (basis *ᵥ trajectory s) j)
    ((basis *ᵥ (segMatrix 1 1 (eigenvalues k) *ᵥ trajectory t)) j) t at h
  simpa only [mixedTrajectory, segMatrix, Matrix.one_mul, Matrix.mul_one,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, basisInv_mul_basis, Matrix.mul_one] using h

private abbrev mixedCertificate :=
  WantedExt.Biology.TimeVaryingDynamicNetworkWanted.spectral_solution
    (d := 2) (r := 1) (S := 2) (by decide) (by decide) 2 (by norm_num)
    switches (by simp [switches]) (by norm_num [switches, Fin.last])
    (by intro a b hab; exact Nat.cast_lt.mpr hab)
    basis basisInv basis_mul_basisInv basisInv_mul_basis eigenvalues
    (by
      intro k hk he
      fin_cases k
      · have h := congrFun he 0
        have hr := congrArg Complex.re h
        norm_num [eigenvalues] at hr
      · simp at hk)
    (by
      intro k j hj
      fin_cases j
      · simp at hj
      · fin_cases k <;> rfl)
    mixedTrajectory mixedTrajectory_deriv
    (continuous_const.matrix_mulVec (by
      apply continuous_pi
      intro j
      fin_cases j
      · exact amplitude_continuous
      · exact continuous_const))

example (k : Fin 2) (t : ℝ) (hl : switches k.castSucc < t) (hu : t ≤ switches k.succ) :
    mixedTrajectory t = (basis * Matrix.diagonal
      (fun j => Complex.exp (eigenvalues k j * ((t - switches k.castSucc) : ℂ))) *
      basisInv) *ᵥ mixedTrajectory (switches k.castSucc) :=
  mixedCertificate.1 k t hl hu

example (k : Fin 2) (t : ℝ) (hl : switches k.castSucc < t) (hu : t ≤ switches k.succ) :
    mixedTrajectory t 0 = Complex.exp (eigenvalues k 0 * ((t - switches k.castSucc) : ℂ)) *
      amplitude (switches k.castSucc) + 1 := by
  have h := mixedCertificate.2.1 k t 0 hl hu
  simp only [growthRate_add_oscFreq] at h
  rw [sum_first (fun j : Fin 2 => basis 0 j *
    Complex.exp (eigenvalues k j * ((t - switches k.castSucc) : ℂ)) *
      (basisInv *ᵥ mixedTrajectory (switches k.castSucc)) j),
    sum_last (fun j : Fin 2 => basis 0 j *
      (basisInv *ᵥ mixedTrajectory (switches k.castSucc)) j)] at h
  simpa [basis, basisInv, mixedTrajectory, trajectory, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] using h

example (t : ℝ) : modeCoords (by decide : 1 ≤ 2) basisInv mixedTrajectory t 0 =
    amplitude t := by
  simp [modeCoords, mixedTrajectory, Matrix.mulVec_mulVec, basisInv_mul_basis, trajectory]

example (k : Fin 2) (t : ℝ) (hl : switches k.castSucc < t) (hu : t < switches k.succ) :
    HasDerivAt (fun s => modeCoords (by decide : 1 ≤ 2) basisInv mixedTrajectory s 0)
      (eigenvalues k 0 * modeCoords (by decide : 1 ≤ 2) basisInv mixedTrajectory t 0) t :=
  mixedCertificate.2.2.2.1 k 0 t hl hu

end DomainsTest.Biology.Neuroscience.TimeVaryingDynamicNetworkSpectral
