/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.DiscreteRenewal
import Mathlib.Analysis.Matrix.Normed

/-!
# Tests for the discrete renewal equations

Witnesses for the declarations of `Domains.Biology.Ecology.DiscreteRenewal` with the kernel that
gives `2` offspring at age `1` (`k(1) = 2`, `k(s) = 0` otherwise) and the input of one birth at time
`0` (`g(0) = 1`):

* the kernel satisfies A1–A3, with `ℛ₀ = 2` and the mean age `1`;
* the births `b(t) = 2^t` solve the renewal equation;
* the Euler–Lotka equation `k̄(ρ) = 1` has the root `ρ = 2`, and the limit of `ρ^{-t} b(t)` of
  Feller's theorem, `ḡ(ρ) / ∑ s k(s) ρ^{-s}`, is `1`, the value of `2^{-t} · 2^t`;
* for systems, the matrix kernel with `K(1) = [[2, 1], [1, 2]]` and `K(s) = 0` otherwise, whose
  resolvent is `R(t) = K(1)^t`, satisfies A4–A7; the spectral radius of `K̄(ρ)` is `3 / ρ`, so that
  `ℛ₀ = 3` and `ρ = 3` is the root of the Euler–Lotka equation.
-/

open Finset
open Domains.Biology.Ecology.DiscreteRenewal

namespace DomainsTest.Biology.Ecology.DiscreteRenewal

/-- The kernel: `2` offspring at age `1`. -/
def kernel : ℕ → ℝ := fun s => if s = 1 then 2 else 0

/-- The input: one birth at time `0`. -/
def input : ℕ → ℝ := fun t => if t = 0 then 1 else 0

theorem summable_kernel : Summable fun s : ℕ => kernel (s + 1) := by
  refine summable_of_ne_finset_zero (s := {0}) fun s hs => ?_
  have : s ≠ 0 := by simpa using hs
  simp [kernel, this]

example : IsRenewalKernel kernel where
  nonneg t := by unfold kernel; split_ifs <;> norm_num
  exists_pos := ⟨1, le_rfl, by simp [kernel]⟩
  summable := summable_kernel
  zero := by simp [kernel]
  not_periodic := Nat.dvd_one.mp (Nat.setGcd_dvd_of_mem (s := {s | 0 < kernel s}) (n := 1)
    (by simp [kernel]))

theorem R₀_kernel : R₀ kernel = 2 := by
  unfold R₀
  rw [tsum_eq_single 0 (fun s hs => by simp [kernel, hs])]
  simp [kernel]

theorem kbar_kernel : kbar kernel 2 = 1 := by
  unfold kbar
  rw [tsum_eq_single 0 (fun s hs => by simp [kernel, hs])]
  simp [kernel]

theorem meanAgeAt_kernel : meanAgeAt kernel 2 = 1 := by
  unfold meanAgeAt
  rw [tsum_eq_single 0 (fun s hs => by simp [kernel, hs])]
  simp [kernel]

theorem gbar_input (ρ : ℝ) : gbar input ρ = 1 := by
  unfold gbar
  rw [tsum_eq_single 0 (fun t ht => by simp [input, ht])]
  simp [input]

/-- The births `2^t` solve the renewal equation with this kernel and input. -/
example : RenewalEq kernel input fun t => (2 : ℝ) ^ t := by
  intro t
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [input]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [Finset.sum_eq_single 1]
    · simp [kernel, input, pow_succ]
      ring
    · intro s _ hne
      simp [kernel, hne]
    · intro h
      exfalso
      apply h
      simp

/-- The limit `ḡ(ρ) / ∑ s k(s) ρ^{-s}` of Feller's theorem at the root `ρ = 2` is `1`. -/
example : gbar input 2 / meanAgeAt kernel 2 = 1 := by
  rw [gbar_input, meanAgeAt_kernel]
  norm_num

/-! ### A system -/

open Matrix

/-- The matrix kernel: `K(1) = [[2, 1], [1, 2]]` and `K(s) = 0` otherwise. -/
noncomputable def sysKernel : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun s =>
  if s = 1 then !![2, 1; 1, 2] else 0

/-- The resolvent: `R(t) = K(1)^t` for `t ≥ 1`. -/
noncomputable def sysResolvent : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
  if t = 0 then 0 else (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) ^ t

theorem sysResolvent_two : sysResolvent 2 = !![5, 4; 4, 5] := by
  simp [sysResolvent, pow_two]
  norm_num

theorem sysResolvent_three : sysResolvent 3 = !![14, 13; 13, 14] := by
  simp [sysResolvent, pow_succ]
  norm_num

example : IsSystemKernel sysKernel sysResolvent where
  zero := by simp [sysKernel]
  nonneg t i j := by
    unfold sysKernel
    split_ifs
    · fin_cases i <;> fin_cases j <;> simp
    · simp
  exists_ne_zero := ⟨1, by simp [sysKernel, ← Matrix.ext_iff]⟩
  summable i j := by
    refine summable_of_ne_finset_zero (s := {1}) fun t ht => ?_
    have : t ≠ 1 := by simpa using ht
    simp [sysKernel, this]
  resolvent t := by
    rcases Nat.lt_or_ge t 2 with ht | ht
    · interval_cases t
      · simp [sysResolvent, sysKernel]
      · simp [sysResolvent, sysKernel]
    · rw [Finset.sum_eq_single 1]
      · have h1 : t ≠ 1 := by omega
        have h0 : t - 1 ≠ 0 := by omega
        have h2 : t ≠ 0 := by omega
        simp only [sysKernel, sysResolvent, ite_true, h1, h0, h2, ite_false, add_zero]
        rw [← pow_succ']
        congr 1
        omega
      · intro s _ hs
        simp [sysKernel, hs]
      · intro h
        exfalso
        apply h
        simp
        omega
  exists_pos := ⟨2, fun i j => by
    rw [sysResolvent_two]
    fin_cases i <;> fin_cases j <;> simp⟩
  coprime := ⟨2, 3, by
    rw [sysResolvent_two]
    intro h
    have := congrFun (congrFun h 0) 0
    simp at this, by
    rw [sysResolvent_three]
    intro h
    have := congrFun (congrFun h 0) 0
    simp at this, by norm_num⟩

open scoped Matrix.Norms.Operator in
/-- The spectral radius of the symmetric matrix `[[a, b], [b, a]]` of nonnegative reals is `a + b`:
the eigenvalue `a + b` of the vector `(1, 1)` and the maximal row sum. -/
theorem spectralRadius_symm (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    spectralRadius ℂ !![(a : ℂ), b; b, a] = ENNReal.ofReal (a + b) := by
  apply le_antisymm
  · refine (spectralRadius_le_nnNorm (𝕜 := ℂ) _).trans ?_
    rw [Matrix.linfty_opNNNorm_def, ENNReal.ofReal]
    have hsum : (‖a‖₊ + ‖b‖₊ : NNReal) = (a + b).toNNReal := by
      apply NNReal.eq
      simp [abs_of_nonneg ha, abs_of_nonneg hb, Real.coe_toNNReal _ (add_nonneg ha hb)]
    have hsum' : (‖b‖₊ + ‖a‖₊ : NNReal) = (a + b).toNNReal := by
      rw [add_comm]
      exact hsum
    refine ENNReal.coe_le_coe.mpr (Finset.sup_le fun i _ => ?_)
    fin_cases i <;> simp [Fin.sum_univ_two]
    · exact hsum.le
    · exact hsum'.le
  · have hmem : ((a + b : ℝ) : ℂ) ∈ spectrum ℂ !![(a : ℂ), b; b, a] := by
      rw [spectrum.mem_iff]
      intro hu
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
      rw [show algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) ((a + b : ℝ) : ℂ) - !![(a : ℂ), b; b, a] =
        !![(b : ℂ), -b; -b, b] by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]] at hdet
      simp [Matrix.det_fin_two_of] at hdet
    refine le_iSup₂_of_le _ (spectrum_subset_quasispectrum ℂ _ hmem) ?_
    have hn : ‖((a + b : ℝ) : ℂ)‖₊ = (a + b).toNNReal := by
      apply NNReal.eq
      simp only [coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg (add_nonneg ha hb),
        Real.coe_toNNReal _ (add_nonneg ha hb)]
    rw [ENNReal.ofReal, hn]

/-- The spectral radius of `K̄(ρ)` for `ρ > 0` is `3 / ρ`: `ℛ₀ = 3`. -/
theorem radiusKbar_sysKernel {ρ : ℝ} (hρ : 0 < ρ) : radiusKbar sysKernel ρ = 3 / ρ := by
  have hK : Kbar sysKernel ρ = !![2 / ρ, 1 / ρ; 1 / ρ, 2 / ρ] := by
    ext i j
    unfold Kbar
    rw [tsum_eq_single 0 (fun s hs => by simp [sysKernel, hs])]
    fin_cases i <;> fin_cases j <;> simp [sysKernel, div_eq_inv_mul, mul_comm]
  unfold radiusKbar
  rw [hK]
  have h := spectralRadius_symm (2 / ρ) (1 / ρ) (by positivity) (by positivity)
  rw [show ((!![2 / ρ, 1 / ρ; 1 / ρ, 2 / ρ] : Matrix (Fin 2) (Fin 2) ℝ).map ((↑) : ℝ → ℂ)) =
    !![((2 / ρ : ℝ) : ℂ), ((1 / ρ : ℝ) : ℂ); ((1 / ρ : ℝ) : ℂ), ((2 / ρ : ℝ) : ℂ)] by
    ext i j; fin_cases i <;> fin_cases j <;> simp, h,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- `ρ = 3` is a root of the Euler–Lotka equation of the system. -/
example : IsEulerLotkaRoot sysKernel 3 := by
  refine ⟨by norm_num, fun i j => ?_, by rw [radiusKbar_sysKernel (by norm_num)]; norm_num⟩
  refine summable_of_ne_finset_zero (s := {0}) fun s hs => ?_
  have : s ≠ 0 := by simpa using hs
  simp [sysKernel, this]

end DomainsTest.Biology.Ecology.DiscreteRenewal
