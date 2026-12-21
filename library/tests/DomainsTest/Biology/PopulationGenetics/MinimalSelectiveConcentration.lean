/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.MinimalSelectiveConcentration
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Set.Basic

/-!
# Minimal selective concentration for `s c = -2 + c` and a quadratic perturbation

For `s c = -2 + 1 * c` with `MIC_susc = 4`, `MIC_res = 6` and cost `δ = 2`, applying
`WantedExt.Biology.MinimalSelectiveConcentrationWanted.minimal_selective_concentration` gives a
witness `MSC` with `MSC = 2`: this file checks the theorem's conclusions on this instance as
statements about that witness. `MSC` lies in `(0, 4)` with `s MSC = 0`, is the unique zero on
`[0, 4]`, and `s` is negative on `Ico 0 MSC` and positive on `Ioc MSC 4`. The selective
concentrations below `6` are exactly `Ioo MSC 6`, with `Ioo 4 6` strictly contained in it. With
geometric-ratio competitions (`N_R t = r ^ t`, `N_S t = 1`, `w_R / w_S = r`), the resistant
frequency is strictly antitone at `c = 1` and strictly monotone at `c = 3` and, in the extended
window, at `c = 5`. The affine error bound gives `|MSC - 2 / 1| ≤ (1 / 10) / 1`, and cost
`δ' = 1` scales as `1 = (1 / 2) * MSC` with `1 ≤ MSC` and `1 < MSC`.

For the non-affine `s₂ c = -2 + 1 * c + c * c * (1 / 100)` with the same `MIC_susc`, `MIC_res`
and `δ`, the approximation clause gives `|MSC - 2 / 1| ≤ (16 / 100) / 1` with nonzero error,
and the witness differs from the affine zero (`MSC ≠ 2`).

Source: E. Gullberg, S. Cao, O. G. Berg, C. Ilbäck, L. Sandegren, D. Hughes and D. I. Andersson,
*Selection of resistant bacteria at very low antibiotic concentrations*, PLoS Pathogens 7 (2011),
e1002158, Results, Materials and Methods ("Competition experiments") and Discussion,
https://doi.org/10.1371/journal.ppat.1002158.
-/

namespace DomainsTest.Biology.PopulationGenetics.MinimalSelectiveConcentration

open WantedExt.Biology.MinimalSelectiveConcentrationWanted

example :
    ∃ MSC : ℝ, MSC = 2 ∧
      MSC ∈ Set.Ioo 0 4 ∧
      (fun c : ℝ => -2 + 1 * c) MSC = 0 ∧
      (∀ c ∈ Set.Icc (0:ℝ) 4, (fun c : ℝ => -2 + 1 * c) c = 0 → c = MSC) ∧
      (∀ c ∈ Set.Ico 0 MSC, (fun c : ℝ => -2 + 1 * c) c < 0) ∧
      (∀ c ∈ Set.Ioc MSC 4, 0 < (fun c : ℝ => -2 + 1 * c) c) ∧
      {c | c ∈ Set.Ico (0:ℝ) 6 ∧ 0 < (fun c : ℝ => -2 + 1 * c) c} = Set.Ioo MSC 6 ∧
      Set.Ioo (4:ℝ) 6 ⊂ Set.Ioo MSC 6 ∧
      StrictAnti (resistantFrequency
        (fun t : ℕ => (Real.exp (-2 + 1 * (1:ℝ))) ^ t) (fun _ : ℕ => (1:ℝ))) ∧
      StrictMono (resistantFrequency
        (fun t : ℕ => (Real.exp (-2 + 1 * (3:ℝ))) ^ t) (fun _ : ℕ => (1:ℝ))) ∧
      StrictMono (resistantFrequency
        (fun t : ℕ => (Real.exp (-2 + 1 * (5:ℝ))) ^ t) (fun _ : ℕ => (1:ℝ))) ∧
      |MSC - 2 / 1| ≤ (1 / 10) / 1 ∧
      ((1:ℝ) = (1 / 2) * MSC ∧ (1:ℝ) ≤ MSC ∧ (1:ℝ) < MSC) := by
  have hMIC_susc : (0:ℝ) ≤ 4 := by norm_num
  have hMIC : (4:ℝ) < 6 := by norm_num
  have hδ : (0:ℝ) < 2 := by norm_num
  have hcost : (fun c : ℝ => -2 + 1 * c) 0 = -2 := by norm_num
  have hcontinuous : ContinuousOn (fun c : ℝ => -2 + 1 * c) (Set.Icc 0 4) :=
    (continuous_const.add (continuous_const.mul continuous_id')).continuousOn
  have hincreasing : StrictMonoOn (fun c : ℝ => -2 + 1 * c) (Set.Icc 0 4) := by
    intro a _ b _ hab
    change -2 + 1 * a < -2 + 1 * b
    linarith
  have hendpoint : (0:ℝ) < (fun c : ℝ => -2 + 1 * c) 4 := by norm_num
  obtain ⟨MSC, hMSC_mem, hsMSC, huniq, hneg, hpos, hwindow, hfreq, happrox, hexact⟩ :=
    minimal_selective_concentration (fun c : ℝ => -2 + 1 * c) 4 6 2
      hMIC_susc hMIC hδ hcost hcontinuous hincreasing hendpoint
  have haff : ∀ c ∈ Set.Icc (0:ℝ) 4, (fun c : ℝ => -2 + 1 * c) c = -2 + 1 * c :=
    fun _ _ => rfl
  obtain ⟨hMSC_eq, hscale⟩ := hexact 1 one_pos haff
  have hMSC2 : MSC = 2 := by rw [hMSC_eq]; norm_num
  have hupper : ∀ c ∈ Set.Ioo (4:ℝ) 6, 0 < (fun c : ℝ => -2 + 1 * c) c := by
    intro c hc
    have hc4 : (4:ℝ) < c := hc.1
    change (0:ℝ) < -2 + 1 * c
    linarith
  obtain ⟨hseteq, hssub⟩ := hwindow hupper
  have hfreq1 := hfreq 1 (fun t : ℕ => (Real.exp (-2 + 1 * (1:ℝ))) ^ t)
    (fun _ : ℕ => (1:ℝ)) (Real.exp (-2 + 1 * (1:ℝ))) 1
    (fun t => pow_pos (Real.exp_pos _) t) (fun _ => one_pos)
    (Real.exp_pos _) one_pos (div_one _)
    (by intro t; simp only [div_one]; rw [pow_succ]; ring)
  have hAnti1 : StrictAnti (resistantFrequency
      (fun t : ℕ => (Real.exp (-2 + 1 * (1:ℝ))) ^ t) (fun _ : ℕ => (1:ℝ))) :=
    hfreq1.1 ⟨by norm_num, by rw [hMSC2]; norm_num⟩
  have hfreq3 := hfreq 3 (fun t : ℕ => (Real.exp (-2 + 1 * (3:ℝ))) ^ t)
    (fun _ : ℕ => (1:ℝ)) (Real.exp (-2 + 1 * (3:ℝ))) 1
    (fun t => pow_pos (Real.exp_pos _) t) (fun _ => one_pos)
    (Real.exp_pos _) one_pos (div_one _)
    (by intro t; simp only [div_one]; rw [pow_succ]; ring)
  have hMono3 : StrictMono (resistantFrequency
      (fun t : ℕ => (Real.exp (-2 + 1 * (3:ℝ))) ^ t) (fun _ : ℕ => (1:ℝ))) :=
    hfreq3.2.1 ⟨by rw [hMSC2]; norm_num, by norm_num⟩
  have hfreq5 := hfreq 5 (fun t : ℕ => (Real.exp (-2 + 1 * (5:ℝ))) ^ t)
    (fun _ : ℕ => (1:ℝ)) (Real.exp (-2 + 1 * (5:ℝ))) 1
    (fun t => pow_pos (Real.exp_pos _) t) (fun _ => one_pos)
    (Real.exp_pos _) one_pos (div_one _)
    (by intro t; simp only [div_one]; rw [pow_succ]; ring)
  have hMono5 : StrictMono (resistantFrequency
      (fun t : ℕ => (Real.exp (-2 + 1 * (5:ℝ))) ^ t) (fun _ : ℕ => (1:ℝ))) :=
    hfreq5.2.2 hupper ⟨by rw [hMSC2]; norm_num, by norm_num⟩
  have hhyp : ∀ c ∈ Set.Icc (0:ℝ) 4, |c - MSC| ≤ 1 →
      |(fun c : ℝ => -2 + 1 * c) c - (-2 + 1 * c)| ≤ 1 / 10 := by
    intro c _ _
    have h0 : (fun c : ℝ => -2 + 1 * c) c = -2 + 1 * c := rfl
    rw [h0, sub_self, abs_zero]
    norm_num
  have hbnd := happrox 1 (1 / 10) 1 one_pos (by norm_num) (by norm_num) hhyp
  obtain ⟨hsc1, hsc2, hsc3, hsc4⟩ := hscale 1 1 one_pos (by norm_num) (by norm_num)
  have hlt : (1:ℝ) < MSC := hsc4 (by norm_num)
  exact ⟨MSC, hMSC2, hMSC_mem, hsMSC, huniq, hneg, hpos, hseteq, hssub,
    hAnti1, hMono3, hMono5, hbnd, hsc2, hsc3, hlt⟩

example :
    ∃ MSC : ℝ, MSC ∈ Set.Ioo 0 4 ∧
      (fun c : ℝ => -2 + 1 * c + c * c * (1 / 100)) MSC = 0 ∧
      |MSC - 2 / 1| ≤ (16 / 100) / 1 ∧ MSC ≠ 2 := by
  have hMIC_susc : (0:ℝ) ≤ 4 := by norm_num
  have hMIC : (4:ℝ) < 6 := by norm_num
  have hδ : (0:ℝ) < 2 := by norm_num
  have hcost : (fun c : ℝ => -2 + 1 * c + c * c * (1 / 100)) 0 = -2 := by norm_num
  have hcontinuous :
      ContinuousOn (fun c : ℝ => -2 + 1 * c + c * c * (1 / 100)) (Set.Icc 0 4) :=
    ((continuous_const.add (continuous_const.mul continuous_id')).add
      ((continuous_id'.mul continuous_id').mul continuous_const)).continuousOn
  have hincreasing :
      StrictMonoOn (fun c : ℝ => -2 + 1 * c + c * c * (1 / 100)) (Set.Icc 0 4) := by
    intro a ha b _ hab
    change -2 + 1 * a + a * a * (1 / 100) < -2 + 1 * b + b * b * (1 / 100)
    have hsq : a * a ≤ b * b := mul_self_le_mul_self ha.1 hab.le
    linarith
  have hendpoint : (0:ℝ) < (fun c : ℝ => -2 + 1 * c + c * c * (1 / 100)) 4 := by
    norm_num
  obtain ⟨MSC, hMSC_mem, hsMSC, _, _, _, _, _, happrox, _⟩ :=
    minimal_selective_concentration
      (fun c : ℝ => -2 + 1 * c + c * c * (1 / 100)) 4 6 2
      hMIC_susc hMIC hδ hcost hcontinuous hincreasing hendpoint
  have hhyp : ∀ c ∈ Set.Icc (0:ℝ) 4, |c - MSC| ≤ 1 →
      |(fun c : ℝ => -2 + 1 * c + c * c * (1 / 100)) c - (-2 + 1 * c)| ≤ 16 / 100 := by
    intro c hc _
    have heq : (fun c : ℝ => -2 + 1 * c + c * c * (1 / 100)) c - (-2 + 1 * c) =
        c * c * (1 / 100) := by ring
    rw [heq]
    have hcc : (0:ℝ) ≤ c * c := mul_nonneg hc.1 hc.1
    have h100 : (0:ℝ) ≤ 1 / 100 := by norm_num
    have hnn : (0:ℝ) ≤ c * c * (1 / 100) := mul_nonneg hcc h100
    rw [abs_of_nonneg hnn]
    have hle := mul_self_le_mul_self hc.1 hc.2
    norm_num at hle
    linarith
  have hbnd := happrox 1 (16 / 100) 1 one_pos (by norm_num) (by norm_num) hhyp
  have hs2ne : (fun c : ℝ => -2 + 1 * c + c * c * (1 / 100)) 2 ≠ 0 := by norm_num
  have hne : MSC ≠ 2 := by
    rintro rfl
    exact hs2ne hsMSC
  exact ⟨MSC, hMSC_mem, hsMSC, hbnd, hne⟩

end DomainsTest.Biology.PopulationGenetics.MinimalSelectiveConcentration
