/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.TimeSinceImmunizationSIR
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-!
# Time since immunization with finitely many age classes

`IsClassSolution` uses nearest-class transfers in host age and continuous transport in time
since recovery or vaccination. `isClassSolution_zero` recovers independent copies of the
original model. `IsClassSolution.infected_sum` cancels all interior ageing transfers.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Epidemiology.TimeSinceImmunizationSIR

open MeasureTheory Set

variable {n m : ℕ}

/-- **Net ageing into a class.** For class populations `x`, the outflow from class `i` is
`ν i * x i`, received by the next class if there is one. There is no external inflow to the
first class. A zero rate in the last class makes it open-ended. This is the consecutive-class
flux convention used here. -/
def netAgeing (ν x : Fin n → ℝ) (i : Fin n) : ℝ :=
  let F : Fin (n + 1) → ℝ := Fin.cons 0 (fun k => ν k * x k)
  F i.castSucc - F i.succ

/-- **Net transfer of an immune density.** At time since acquisition `τ`, both the source
and the receiving class must still count the cohort in their respective windows `T`. The
outgoing term charges the source once, regardless of the next class's window. -/
def immuneAgeing (ν T : Fin n → ℝ) (x : Fin n → ℝ → ℝ) (i : Fin n) : ℝ → ℝ :=
  (Icc 0 (T i)).indicator fun τ => netAgeing ν (fun k => (Icc 0 (T k)).indicator (x k) τ) i

/-- **Expiry on entry.** The part of the incoming immune population above the receiving
window enters `S`. Only the source's active window is integrated. The outgoing term of
`netAgeing` here is zero since the integral for `k = i` has identical endpoints. -/
def expiryOnEntry (ν T : Fin n → ℝ) (x : Fin n → ℝ → ℝ) (i : Fin n) : ℝ :=
  netAgeing ν (fun k => ∫ τ in min (T i) (T k)..T k, x k τ) i

/-- **Conservation across unequal windows.** For nonnegative window lengths and densities
integrable on their own windows, the immune transfer integrated over the receiving window
plus expiry into `S` equals the net transfer of the active masses. Derived here. -/
theorem immuneAgeing_balance (ν T : Fin n → ℝ) (x : Fin n → ℝ → ℝ) (i : Fin n)
    (hT : ∀ k, 0 ≤ T k) (hx : ∀ k, IntervalIntegrable (x k) volume 0 (T k)) :
    (∫ τ in 0..T i, immuneAgeing ν T x i τ) + expiryOnEntry ν T x i =
      netAgeing ν (fun k => ∫ τ in 0..T k, x k τ) i := by
  let y := fun k => (Icc 0 (T k)).indicator (x k)
  have hy (k) : IntervalIntegrable (y k) volume 0 (T i) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hT i)]
    refine (integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet).mpr ?_
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hT k)).mp (hx k)).mono_set
      (fun _ h => ⟨h.2.1, h.1.2⟩)
  have split (k) : (∫ τ in 0..T i, y k τ) + (∫ τ in min (T i) (T k)..T k, x k τ) =
      ∫ τ in 0..T k, x k τ := by
    have hm := le_min (hT i) (hT k)
    have hk := min_le_right (T i) (T k)
    have he : Ioc 0 (T i) ∩ Icc 0 (T k) = Ioc 0 (min (T i) (T k)) := by
      ext τ
      simp only [mem_inter_iff, mem_Ioc, mem_Icc, le_min_iff]
      exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.1.le, h.2.2⟩⟩
    unfold y
    rw [intervalIntegral.integral_of_le (hT i), setIntegral_indicator measurableSet_Icc,
      he, ← intervalIntegral.integral_of_le hm]
    apply intervalIntegral.integral_add_adjacent_intervals
    · apply (hx k).mono_set
      rw [uIcc_of_le hm, uIcc_of_le (hT k)]
      exact Icc_subset_Icc le_rfl hk
    · apply (hx k).mono_set
      rw [uIcc_of_le hk, uIcc_of_le (hT k)]
      exact Icc_subset_Icc hm le_rfl
  have hact : (∫ τ in 0..T i, immuneAgeing ν T x i τ) =
      ∫ τ in 0..T i, netAgeing ν (fun k => y k τ) i := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le (hT i)] at hτ
    exact indicator_of_mem hτ _
  have hself := split i
  simp only [min_self, intervalIntegral.integral_same, add_zero] at hself
  rw [hact]
  simp only [expiryOnEntry, netAgeing, Fin.cons_succ, min_self, intervalIntegral.integral_same,
    mul_zero, sub_zero]
  generalize i.castSucc = j
  cases j using Fin.cases with
  | zero => simp [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hself]
  | succ k =>
    simp only [Fin.cons_succ]
    rw [intervalIntegral.integral_sub ((hy k).const_mul _) ((hy i).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hself,
      sub_add_eq_add_sub, ← mul_add, split k]

/-- **Finite host-age classes with several vaccines.** Each class has its own model `M i`,
nonnegative doses `p i j t` and nonnegative ageing rate `ν i`. Only active cohorts transfer:
arrivals already past the new window enter `S`. The densities extend to the full nonnegative
ray as in `Model.IsSolution`, but the transfer terms never read past a window. The choice of
consecutive-class transfers is made here.

Source: R. M. Colombo and M. Garavello, *Infectious Diseases Spreading Fought by Multiple
Vaccines Having a Prescribed Time Effect*, Acta Biotheoretica 71 (2023), article 1,
arXiv:2112.14626, §§3–4 (not read; unverified). -/
structure IsClassSolution (M : Fin n → Model m) (ν : Fin n → ℝ) (p : Fin n → Fin m → ℝ → ℝ)
    (Tend : ℝ) (X : Fin n → Trajectory m) : Prop where
  /-- Nonnegative ageing rates. -/
  rates : ∀ i, 0 ≤ ν i
  /-- Nonnegative recovery and vaccination windows. -/
  windows : ∀ i, 0 ≤ (M i).TR ∧ ∀ j, 0 ≤ (M i).T j
  /-- Nonnegative dosing rates. -/
  doses : ∀ i j, ∀ t ∈ Icc 0 Tend, 0 ≤ p i j t
  /-- Recovery and vaccine profiles are integrable when needed to route expiring transfers. -/
  transfers : ∀ k, ν k ≠ 0 → ∀ t ∈ Icc 0 Tend,
    IntervalIntegrable ((X k).R t) volume 0 (M k).TR ∧
    ∀ j, IntervalIntegrable ((X k).V j t) volume 0 ((M k).T j)
  /-- Susceptible balance, including expiry on transfer to a shorter window. -/
  susceptible : ∀ i, ∀ t ∈ Icc 0 Tend, HasDerivWithinAt (X i).S
    (-((M i).ρS * (X i).I t * (X i).S t) + (X i).R t (M i).TR +
      ∑ j, (X i).V j t ((M i).T j) - ∑ j, p i j t + netAgeing ν (fun k => (X k).S t) i +
      expiryOnEntry ν (fun k => (M k).TR) (fun k => (X k).R t) i +
      ∑ j, expiryOnEntry ν (fun k => (M k).T j) (fun k => (X k).V j t) i)
    (Icc 0 Tend) t
  /-- Infected balance with ageing. -/
  infected : ∀ i, ∀ t ∈ Icc 0 Tend, HasDerivWithinAt (X i).I
    ((M i).weightedSusceptibles (X i) t * (X i).I t - (M i).θ * (X i).I t -
      (M i).μ * (X i).I t + netAgeing ν (fun k => (X k).I t) i) (Icc 0 Tend) t
  /-- Recovery transport with ageing. -/
  recovered : ∀ i, McKendrickVonFoerster.IsSolution Tend
    (fun t τ => -((M i).ρR τ * (X i).R t τ * (X i).I t) +
      immuneAgeing ν (fun k => (M k).TR) (fun k => (X k).R t) i τ)
    ((X i).R 0) (fun t => (M i).θ * (X i).I t) (X i).R
  /-- Vaccine-specific transport with ageing. -/
  vaccinated : ∀ i j, McKendrickVonFoerster.IsSolution Tend
    (fun t τ => -((M i).ρV j τ * (X i).V j t τ * (X i).I t) +
      immuneAgeing ν (fun k => (M k).T j) (fun k => (X k).V j t) i τ)
    ((X i).V j 0) (p i j) ((X i).V j)

private theorem netAgeing_zero (x : Fin n → ℝ) (i : Fin n) : netAgeing 0 x i = 0 := by
  have hz (k : Fin (n + 1)) : Fin.cons (α := fun _ => ℝ) 0 (fun _ : Fin n => 0) k = 0 := by
    cases k using Fin.cases <;> simp
  simp only [netAgeing, Pi.zero_apply, zero_mul, hz, sub_zero]

/-- **Zero ageing.** For nonnegative windows and doses, the class equations with zero ageing
are equivalent to the original multi-vaccine equations in each class. Derived here. -/
theorem isClassSolution_zero {M : Fin n → Model m} {p : Fin n → Fin m → ℝ → ℝ}
    {Tend : ℝ} {X : Fin n → Trajectory m}
    (hw : ∀ i, 0 ≤ (M i).TR ∧ ∀ j, 0 ≤ (M i).T j)
    (hp : ∀ i j, ∀ t ∈ Icc 0 Tend, 0 ≤ p i j t) :
    IsClassSolution M 0 p Tend X ↔ ∀ i, (M i).IsSolution (p i) Tend (X i) := by
  constructor
  · intro h i
    exact ⟨by simpa [expiryOnEntry, netAgeing_zero] using h.susceptible i,
      by simpa only [netAgeing_zero, add_zero] using h.infected i,
      by simpa [immuneAgeing, netAgeing_zero] using h.recovered i,
      by simpa [immuneAgeing, netAgeing_zero] using h.vaccinated i⟩
  · intro h
    refine ⟨fun _ => le_rfl, hw, hp, fun _ hne => (hne rfl).elim, ?_, ?_, ?_, ?_⟩ <;> intro i
    · simpa [expiryOnEntry, netAgeing_zero] using (h i).hasDerivWithinAt_S
    · simpa only [netAgeing_zero, add_zero] using (h i).hasDerivWithinAt_I
    · simpa [immuneAgeing, netAgeing_zero] using (h i).transport_R
    · simpa [immuneAgeing, netAgeing_zero] using (h i).transport_V

/-- **Infected population across age classes.** With `n+1` classes, only the last class's
outflow survives summation. Its exit rate is `ν (Fin.last n)` and can be zero. Derived here. -/
theorem IsClassSolution.infected_sum {M : Fin (n + 1) → Model m} {ν : Fin (n + 1) → ℝ}
    {p : Fin (n + 1) → Fin m → ℝ → ℝ} {Tend : ℝ} {X : Fin (n + 1) → Trajectory m}
    (h : IsClassSolution M ν p Tend X) {t : ℝ} (ht : t ∈ Icc 0 Tend) :
    HasDerivWithinAt (fun s => ∑ i, (X i).I s)
      ((∑ i, ((M i).weightedSusceptibles (X i) t * (X i).I t - (M i).θ * (X i).I t -
        (M i).μ * (X i).I t)) - ν (Fin.last n) * (X (Fin.last n)).I t) (Icc 0 Tend) t := by
  let F : Fin (n + 1 + 1) → ℝ := Fin.cons 0 (fun i => ν i * (X i).I t)
  have hsum := (Fin.sum_univ_succ F).symm.trans (Fin.sum_univ_castSucc F)
  have hzero : F 0 = 0 := rfl
  have hlast : F (Fin.last (n + 1)) = ν (Fin.last n) * (X (Fin.last n)).I t := rfl
  rw [hzero, zero_add, hlast] at hsum
  refine (HasDerivWithinAt.fun_sum fun i _ => h.infected i t ht).congr_deriv ?_
  rw [Finset.sum_add_distrib]
  change _ + ∑ i : Fin (n + 1), (F i.castSucc - F i.succ) = _
  simp only [Finset.sum_sub_distrib, hsum]
  ring

end Domains.Biology.Epidemiology.TimeSinceImmunizationSIR
