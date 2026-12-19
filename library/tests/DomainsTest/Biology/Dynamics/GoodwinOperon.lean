/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.GoodwinOperon
import Mathlib.Tactic.NormNum

/-!
# Tests for the Goodwin operon model with state-dependent delays

A concrete instance with constant velocities `velM ≡ 1` and `velI ≡ 2`, unit
concentrations, thresholds `aM = 2` and `aI = 6`, delays `delayM ≡ 2` and `delayI ≡ 3`,
the repressible free-operator fraction `fb x = (1 + x²) / (1 + 3x²)`, and production
and decay rates `βM = 2`, `γM = 1` and `βI = γI = βE = γE = 1` making the constant
state an equilibrium. The tests instantiate the delay bounds on strict velocity bounds,
the constant-delay reduction with velocity ratios one, prove the operon equations at
zero growth and derive the constant-delay Goodwin equations through both directions of
the dynamics equivalence, and prove the zero-delay Goodwin equations and derive the
instantaneous model through both directions of the zero-delay equivalence. A second
instance keeps the same concentrations, thresholds and translation data but uses the
state-dependent transcription velocity `velM2 x = 2 - 1 / (1 + x)` with bounds `1` and
`2` and delay `delayM2 ≡ 4 / 3`; the tests apply the delay-bound conjunct at `t = 1`
to get `1 ≤ delayM2 1 ≤ 2`, a bound that is not tight since the delay equals `4 / 3`.

Source: T. Gedeon, A. R. Humphries, M. C. Mackey, H.-O. Walther and Z. Wang,
"Operon dynamics with state dependent transcription and/or translation delays",
J. Math. Biol. 84 (2022), article 2, Sections 2.1–2.5, Equations (2.1)–(2.22), Table 1,
https://doi.org/10.1007/s00285-021-01693-0.
-/

@[expose] public section

namespace DomainsTest.Biology.GoodwinOperon

open WantedExt.Biology.GoodwinOperonWanted
open Set

private def velM : ℝ → ℝ := fun _ => 1
private def velI : ℝ → ℝ := fun _ => 2
private def concM : ℝ → ℝ := fun _ => 1
private def concI : ℝ → ℝ := fun _ => 1
private def concE : ℝ → ℝ := fun _ => 1
private noncomputable def fb : ℝ → ℝ :=
  fun x => (1 + 1 * Real.rpow x 2) / (1 + 3 * Real.rpow x 2)
private def delayM : ℝ → ℝ := fun _ => 2
private def delayI : ℝ → ℝ := fun _ => 3
private noncomputable def velM2 : ℝ → ℝ := fun x => 2 - 1 / (1 + x)
private noncomputable def delayM2 : ℝ → ℝ := fun _ => 4 / 3

private theorem hμ : (0 : ℝ) ≤ 0 := le_rfl
private theorem haM : (0 : ℝ) < 2 := by norm_num
private theorem haI : (0 : ℝ) < 6 := by norm_num
private theorem hconcentrations :
    ∀ t : ℝ, 0 ≤ concM t ∧ 0 ≤ concI t ∧ 0 ≤ concE t :=
  fun _ => ⟨zero_le_one, zero_le_one, zero_le_one⟩
private theorem hfeedback : IsFeedback fb 3 1 2 :=
  ⟨zero_le_one, one_lt_two, Or.inl ⟨by norm_num, fun x _ => rfl⟩⟩
private theorem hvelocities : ∀ x : ℝ, 0 ≤ x → 0 < velM x ∧ 0 < velI x := by
  intro x _
  have h1 : velM x = 1 := rfl
  have h2 : velI x = 2 := rfl
  rw [h1, h2]
  exact ⟨zero_lt_one, by norm_num⟩
private theorem hcausal : ∀ t : ℝ, 0 ≤ t → 0 ≤ delayM t ∧ 0 ≤ delayI t := by
  intro t _
  have h1 : delayM t = 2 := rfl
  have h2 : delayI t = 3 := rfl
  rw [h1, h2]
  norm_num
private theorem hthresholds :
    HasThresholdDelays 2 6 velM velI concM concE delayM delayI := by
  intro t _
  have hfunM : (fun s : ℝ => velM (concE s)) = fun _ => (1 : ℝ) := rfl
  have hfunI : (fun s : ℝ => velI (concM s)) = fun _ => (2 : ℝ) := rfl
  have hτM : delayM t = 2 := rfl
  have hτI : delayI t = 3 := rfl
  have hsubM : t - (t - 2) = 2 := sub_sub_cancel t 2
  have hsubI : t - (t - 3) = 3 := sub_sub_cancel t 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfunM]
    exact intervalIntegrable_const
  · rw [hfunM, intervalIntegral.integral_const, hτM, smul_eq_mul, mul_one, hsubM]
  · rw [hfunI]
    exact intervalIntegrable_const
  · rw [hfunI, intervalIntegral.integral_const, hτI, smul_eq_mul, hsubI]
    norm_num

private theorem goodwinMain :
    (∀ vMmin vMmax vImin vImax : ℝ,
      0 < vMmin → 0 < vImin →
      (∀ x : ℝ, 0 ≤ x → vMmin ≤ velM x ∧ velM x ≤ vMmax) →
      (∀ x : ℝ, 0 ≤ x → vImin ≤ velI x ∧ velI x ≤ vImax) →
      ∀ t : ℝ, 0 ≤ t →
        2 / vMmax ≤ delayM t ∧ delayM t ≤ 2 / vMmin ∧
        6 / vImax ≤ delayI t ∧ delayI t ≤ 6 / vImin) ∧
    (∀ cM cI : ℝ, 0 < cM → 0 < cI →
      (∀ x : ℝ, 0 ≤ x → velM x = cM) →
      (∀ x : ℝ, 0 ≤ x → velI x = cI) →
      (∀ t : ℝ, 0 ≤ t →
        delayM t = 2 / cM ∧ delayI t = 6 / cI ∧
        0 < delayM t ∧ 0 < delayI t ∧
        velM (concE t) / velM (concE (t - delayM t)) = 1 ∧
        velI (concM t) / velI (concM (t - delayI t)) = 1) ∧
      ((0 : ℝ) = 0 →
        ((1 : ℝ) + 0 = 1 ∧ (1 : ℝ) + 0 = 1 ∧ (1 : ℝ) + 0 = 1) ∧
        (HasDynamics 0 2 1 1 1 1 1 velM velI fb concM concI concE delayM delayI ↔
          HasGoodwinDynamics 2 1 1 1 1 1 fb concM concI concE
            (fun _ => 2 / cM) (fun _ => 6 / cI)))) ∧
    (HasGoodwinDynamics 2 1 1 1 1 1 fb concM concI concE
        (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) ↔
      ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt concM ((fun x => 2 * fb x) (concE t) - 1 * concM t)
          (Ici t) t ∧
        HasDerivWithinAt concI (1 * concM t - 1 * concI t) (Ici t) t ∧
        HasDerivWithinAt concE (1 * concI t - 1 * concE t) (Ici t) t) :=
  goodwinOperon_model_and_reductions
    0 2 1 1 1 1 1 2 6 3 1 2 velM velI fb concM concI concE delayM delayI
    hμ haM haI hconcentrations hfeedback hvelocities hcausal hthresholds

private theorem hbM : ∀ x : ℝ, 0 ≤ x → (1 : ℝ) / 2 ≤ velM x ∧ velM x ≤ 2 := by
  intro x _
  have h1 : velM x = 1 := rfl
  rw [h1]
  norm_num
private theorem hbI : ∀ x : ℝ, 0 ≤ x → (1 : ℝ) ≤ velI x ∧ velI x ≤ 3 := by
  intro x _
  have h2 : velI x = 2 := rfl
  rw [h2]
  norm_num
private theorem delay_bounds_instance :
    (2 : ℝ) / 2 ≤ delayM 0 ∧ delayM 0 ≤ 2 / (1 / 2) ∧
    6 / 3 ≤ delayI 0 ∧ delayI 0 ≤ 6 / 1 :=
  goodwinMain.1 (1 / 2) 2 1 3 (by norm_num) (by norm_num) hbM hbI 0 le_rfl
private theorem delay_bounds_numeric :
    1 ≤ delayM 0 ∧ delayM 0 ≤ 4 ∧ 2 ≤ delayI 0 ∧ delayI 0 ≤ 6 := by
  have h1 : (2 : ℝ) / 2 = 1 := by norm_num
  have h2 : (2 : ℝ) / (1 / 2) = 4 := by norm_num
  have h3 : (6 : ℝ) / 3 = 2 := by norm_num
  have h4 : (6 : ℝ) / 1 = 6 := by norm_num
  simpa only [h1, h2, h3, h4] using delay_bounds_instance

private theorem hbM2 : ∀ x : ℝ, 0 ≤ x → (1 : ℝ) ≤ velM2 x ∧ velM2 x ≤ 2 := by
  intro x hx
  have h1x : (0 : ℝ) < 1 + x := add_pos_of_pos_of_nonneg zero_lt_one hx
  have hle : (1 : ℝ) / (1 + x) ≤ 1 := by
    rw [div_le_one h1x]
    exact le_add_of_nonneg_right hx
  have hpos : (0 : ℝ) ≤ 1 / (1 + x) := div_nonneg zero_le_one (le_of_lt h1x)
  have hdef : velM2 x = 2 - 1 / (1 + x) := rfl
  rw [hdef]
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  refine ⟨?_, sub_le_self 2 hpos⟩
  simpa only [h21] using sub_le_sub_left hle 2
private theorem hvelocities2 : ∀ x : ℝ, 0 ≤ x → 0 < velM2 x ∧ 0 < velI x := by
  intro x hx
  obtain ⟨hlo, -⟩ := hbM2 x hx
  have h2 : velI x = 2 := rfl
  rw [h2]
  exact ⟨lt_of_lt_of_le zero_lt_one hlo, by norm_num⟩
private theorem hcausal2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ delayM2 t ∧ 0 ≤ delayI t := by
  intro t _
  have h1 : delayM2 t = 4 / 3 := rfl
  have h2 : delayI t = 3 := rfl
  rw [h1, h2]
  norm_num
private theorem hthresholds2 :
    HasThresholdDelays 2 6 velM2 velI concM concE delayM2 delayI := by
  intro t _
  have hfunM : (fun s : ℝ => velM2 (concE s)) = fun _ => (3 / 2 : ℝ) := by
    funext s
    have h : velM2 (concE s) = (2 : ℝ) - 1 / (1 + 1) := rfl
    have hval : (2 : ℝ) - 1 / (1 + 1) = 3 / 2 := by norm_num
    exact h.trans hval
  have hfunI : (fun s : ℝ => velI (concM s)) = fun _ => (2 : ℝ) := rfl
  have hτM : delayM2 t = 4 / 3 := rfl
  have hτI : delayI t = 3 := rfl
  have hsubM : t - (t - 4 / 3) = (4 / 3 : ℝ) := sub_sub_cancel t (4 / 3)
  have hsubI : t - (t - 3) = 3 := sub_sub_cancel t 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfunM]
    exact intervalIntegrable_const
  · rw [hfunM, intervalIntegral.integral_const, hτM, smul_eq_mul, hsubM]
    norm_num
  · rw [hfunI]
    exact intervalIntegrable_const
  · rw [hfunI, intervalIntegral.integral_const, hτI, smul_eq_mul, hsubI]
    norm_num
private theorem goodwinMain2 :
    (∀ vMmin vMmax vImin vImax : ℝ,
      0 < vMmin → 0 < vImin →
      (∀ x : ℝ, 0 ≤ x → vMmin ≤ velM2 x ∧ velM2 x ≤ vMmax) →
      (∀ x : ℝ, 0 ≤ x → vImin ≤ velI x ∧ velI x ≤ vImax) →
      ∀ t : ℝ, 0 ≤ t →
        2 / vMmax ≤ delayM2 t ∧ delayM2 t ≤ 2 / vMmin ∧
        6 / vImax ≤ delayI t ∧ delayI t ≤ 6 / vImin) ∧
    (∀ cM cI : ℝ, 0 < cM → 0 < cI →
      (∀ x : ℝ, 0 ≤ x → velM2 x = cM) →
      (∀ x : ℝ, 0 ≤ x → velI x = cI) →
      (∀ t : ℝ, 0 ≤ t →
        delayM2 t = 2 / cM ∧ delayI t = 6 / cI ∧
        0 < delayM2 t ∧ 0 < delayI t ∧
        velM2 (concE t) / velM2 (concE (t - delayM2 t)) = 1 ∧
        velI (concM t) / velI (concM (t - delayI t)) = 1) ∧
      ((0 : ℝ) = 0 →
        ((1 : ℝ) + 0 = 1 ∧ (1 : ℝ) + 0 = 1 ∧ (1 : ℝ) + 0 = 1) ∧
        (HasDynamics 0 2 1 1 1 1 1 velM2 velI fb concM concI concE delayM2 delayI ↔
          HasGoodwinDynamics 2 1 1 1 1 1 fb concM concI concE
            (fun _ => 2 / cM) (fun _ => 6 / cI)))) ∧
    (HasGoodwinDynamics 2 1 1 1 1 1 fb concM concI concE
        (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) ↔
      ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt concM ((fun x => 2 * fb x) (concE t) - 1 * concM t)
          (Ici t) t ∧
        HasDerivWithinAt concI (1 * concM t - 1 * concI t) (Ici t) t ∧
        HasDerivWithinAt concE (1 * concI t - 1 * concE t) (Ici t) t) :=
  goodwinOperon_model_and_reductions
    0 2 1 1 1 1 1 2 6 3 1 2 velM2 velI fb concM concI concE delayM2 delayI
    hμ haM haI hconcentrations hfeedback hvelocities2 hcausal2 hthresholds2
private theorem delay_bounds_varying :
    (2 : ℝ) / 2 ≤ delayM2 1 ∧ delayM2 1 ≤ 2 / 1 ∧
    6 / 3 ≤ delayI 1 ∧ delayI 1 ≤ 6 / 1 :=
  goodwinMain2.1 1 2 1 3 (by norm_num) (by norm_num) hbM2 hbI 1 (by norm_num)
private theorem delay_bounds_varying_numeric :
    1 ≤ delayM2 1 ∧ delayM2 1 ≤ 2 ∧ 2 ≤ delayI 1 ∧ delayI 1 ≤ 6 := by
  have h1 : (2 : ℝ) / 2 = 1 := by norm_num
  have h2 : (2 : ℝ) / 1 = 2 := by norm_num
  have h3 : (6 : ℝ) / 3 = 2 := by norm_num
  have h4 : (6 : ℝ) / 1 = 6 := by norm_num
  simpa only [h1, h2, h3, h4] using delay_bounds_varying
private theorem delay_bounds_varying_strict : 1 < delayM2 1 ∧ delayM2 1 < 2 := by
  have h : delayM2 1 = (4 / 3 : ℝ) := rfl
  rw [h]
  norm_num

private theorem hvMconst : ∀ x : ℝ, 0 ≤ x → velM x = 1 := fun _ _ => rfl
private theorem hvIconst : ∀ x : ℝ, 0 ≤ x → velI x = 2 := fun _ _ => rfl
private theorem const_delays_instance :
    delayM 5 = 2 ∧ delayI 5 = 3 ∧ 0 < delayM 5 ∧ 0 < delayI 5 ∧
    velM (concE 5) / velM (concE (5 - delayM 5)) = 1 ∧
    velI (concM 5) / velI (concM (5 - delayI 5)) = 1 := by
  have h := (goodwinMain.2.1 1 2 zero_lt_one (by norm_num) hvMconst hvIconst).1 5 (by norm_num)
  have h1 : (2 : ℝ) / 1 = 2 := by norm_num
  have h2 : (6 : ℝ) / 2 = 3 := by norm_num
  simpa only [h1, h2] using h

private theorem hfb1 : fb 1 = 1 / 2 := by
  have hrpow : Real.rpow (1 : ℝ) 2 = 1 := Real.one_rpow 2
  simp only [fb, hrpow]
  norm_num

private theorem dynamics_holds :
    HasDynamics 0 2 1 1 1 1 1 velM velI fb concM concI concE delayM delayI := by
  intro t _
  have hMt : concM t = 1 := rfl
  have hIt : concI t = 1 := rfl
  have hEt : concE t = 1 := rfl
  have hMd : concM (t - delayI t) = 1 := rfl
  have hEd : concE (t - delayM t) = 1 := rfl
  have hvMt : velM (concE t) = 1 := rfl
  have hvIt : velI (concM t) = 2 := rfl
  have hvelM1 : velM 1 = 1 := rfl
  have hvelI1 : velI 1 = 2 := rfl
  have hexpM : Real.exp (-(0 : ℝ) * delayM t) = 1 := by
    simp only [neg_zero, zero_mul, Real.exp_zero]
  have hexpI : Real.exp (-(0 : ℝ) * delayI t) = 1 := by
    simp only [neg_zero, zero_mul, Real.exp_zero]
  have hvalM : 2 * Real.exp (-(0 : ℝ) * delayM t) *
      (velM (concE t) / velM (concE (t - delayM t))) *
      fb (concE (t - delayM t)) - (1 + 0) * concM t = 0 := by
    simp only [hexpM, hvMt, hEd, hfb1, hMt, hvelM1]
    norm_num
  have hvalI : 1 * Real.exp (-(0 : ℝ) * delayI t) *
      (velI (concM t) / velI (concM (t - delayI t))) *
      concM (t - delayI t) - (1 + 0) * concI t = 0 := by
    simp only [hexpI, hvIt, hMd, hIt, hvelI1]
    norm_num
  have hvalE : 1 * concI t - (1 + 0) * concE t = 0 := by
    simp only [hIt, hEt]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hvalM]
    exact hasDerivWithinAt_const t (Ici t) (1 : ℝ)
  · rw [hvalI]
    exact hasDerivWithinAt_const t (Ici t) (1 : ℝ)
  · rw [hvalE]
    exact hasDerivWithinAt_const t (Ici t) (1 : ℝ)

private theorem goodwin_of_dynamics :
    HasGoodwinDynamics 2 1 1 1 1 1 fb concM concI concE
      (fun _ => (2 : ℝ) / 1) (fun _ => (6 : ℝ) / 2) := by
  have hiff := ((goodwinMain.2.1 1 2 zero_lt_one (by norm_num) hvMconst hvIconst).2 rfl).2
  exact hiff.mp dynamics_holds
private theorem dynamics_of_goodwin :
    HasDynamics 0 2 1 1 1 1 1 velM velI fb concM concI concE delayM delayI := by
  have hiff := ((goodwinMain.2.1 1 2 zero_lt_one (by norm_num) hvMconst hvIconst).2 rfl).2
  exact hiff.mpr goodwin_of_dynamics

private theorem zero_delay_holds :
    HasGoodwinDynamics 2 1 1 1 1 1 fb concM concI concE
      (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) := by
  intro t _
  have hMt : concM t = 1 := rfl
  have hIt : concI t = 1 := rfl
  have hEt : concE t = 1 := rfl
  have hEd : concE (t - (fun _ => (0 : ℝ)) t) = 1 := rfl
  have hMd : concM (t - (fun _ => (0 : ℝ)) t) = 1 := rfl
  have hvalM : 2 * fb (concE (t - (fun _ => (0 : ℝ)) t)) - 1 * concM t = 0 := by
    simp only [hEd, hfb1, hMt]
    norm_num
  have hvalI : 1 * concM (t - (fun _ => (0 : ℝ)) t) - 1 * concI t = 0 := by
    simp only [hMd, hIt]
    norm_num
  have hvalE : 1 * concI t - 1 * concE t = 0 := by
    simp only [hIt, hEt]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hvalM]
    exact hasDerivWithinAt_const t (Ici t) (1 : ℝ)
  · rw [hvalI]
    exact hasDerivWithinAt_const t (Ici t) (1 : ℝ)
  · rw [hvalE]
    exact hasDerivWithinAt_const t (Ici t) (1 : ℝ)

private theorem instantaneous_holds :
    ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt concM ((fun x => 2 * fb x) (concE t) - 1 * concM t)
        (Ici t) t ∧
      HasDerivWithinAt concI (1 * concM t - 1 * concI t) (Ici t) t ∧
      HasDerivWithinAt concE (1 * concI t - 1 * concE t) (Ici t) t :=
  goodwinMain.2.2.mp zero_delay_holds
private theorem zero_delay_of_instantaneous :
    HasGoodwinDynamics 2 1 1 1 1 1 fb concM concI concE
      (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) :=
  goodwinMain.2.2.mpr instantaneous_holds

end DomainsTest.Biology.GoodwinOperon
