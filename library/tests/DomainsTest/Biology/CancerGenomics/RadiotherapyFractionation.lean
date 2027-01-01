/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.RadiotherapyFractionation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests for optimal radiotherapy fractionation with dose bounds in the three regimes of the
healing problem: the boundary case `⌊λ₀⌋ = ⌊ρ₀⌋`, hyperfractionation for `ω_δ > 0`,
hypofractionation for `ω_δ < 0` (both of its candidates), and the degenerate case `ω_δ = 0`, also
with `⌊λ₀⌋ = ⌊ρ₀⌋`. -/

public section

open Domains.Biology.CancerGenomics.RadiotherapyFractionation

namespace DomainsTest.Biology.CancerGenomics.RadiotherapyFractionation

/-- Data with `α₀ = β₀ = δ = 1`, `d_min = 1`, so `φ₀ r = r + r²`. -/
noncomputable def mk (αT βT dmax γ : ℝ) (hαT : 0 < αT) (hβT : 0 < βT) (hd : 1 < dmax)
    (hγ : 0 < γ) : Params where
  αT := αT
  βT := βT
  α0 := 1
  β0 := 1
  δ := 1
  dmin := 1
  dmax := dmax
  γ := γ
  αT_pos := hαT
  βT_pos := hβT
  α0_pos := one_pos
  β0_pos := one_pos
  δ_pos := one_pos
  dmin_pos := one_pos
  dmin_lt_dmax := hd
  γ_pos := hγ

/-- The schedule `(d₀, d₁)` as a dose vector. -/
def two (a b : ℝ) : Fin 2 → ℝ := ![a, b]

section Boundary

/-- Boundary regime: `d_max = 11/10`, `γ_OAR = 5`, so `λ₀ = 500/231` and `ρ₀ = 5/2`. -/
noncomputable def Pb : Params := mk 1 1 (11 / 10) 5 one_pos one_pos (by norm_num) (by norm_num)

lemma Pb_lambda0 : Pb.lambda0 = 500 / 231 := by
  rw [Params.lambda0, max_eq_right] <;> norm_num [Params.phi0, Pb, mk]

lemma Pb_floor : ⌊Pb.lambda0⌋₊ = 2 ∧ ⌊Pb.rho0⌋₊ = 2 := by
  rw [Pb_lambda0]
  constructor <;> rw [Nat.floor_eq_iff (by norm_num [Params.rho0, Params.phi0, Pb, mk])] <;>
    norm_num [Params.rho0, Params.phi0, Pb, mk]

lemma Pb_rho0 : 2 ≤ Pb.rho0 := by norm_num [Params.rho0, Params.phi0, Pb, mk]

/-- The unique solution: two fractions at `d_max`. -/
example : Pb.IsOptimal 2 (fun _ => 11 / 10) := by
  have h := (Pb.isOptimal_iff_of_floor_eq Pb_rho0 (Pb_floor.1.trans Pb_floor.2.symm)
    (N := 2) (d := fun _ => Pb.dmax)).2 ⟨Pb_floor.1.symm, fun _ => rfl⟩
  exact h

/-- A feasible schedule with one dose below `d_max` is not optimal. -/
example : Pb.Feasible 2 (two 1 (11 / 10)) ∧ ¬ Pb.IsOptimal 2 (two 1 (11 / 10)) := by
  refine ⟨⟨by norm_num, fun i => ?_, ?_⟩, fun h => ?_⟩
  · fin_cases i <;> norm_num [two, Pb, mk]
  · norm_num [Params.oarEffect, two, Fin.sum_univ_two, Pb, mk]
  · have := ((Pb.isOptimal_iff_of_floor_eq Pb_rho0
      (Pb_floor.1.trans Pb_floor.2.symm)).1 h).2 0
    norm_num [two, Pb, mk] at this

/-- Fewer fractions are not optimal either. -/
example : ¬ Pb.IsOptimal 1 (fun _ => 11 / 10) := fun h => by
  have := ((Pb.isOptimal_iff_of_floor_eq Pb_rho0 (Pb_floor.1.trans Pb_floor.2.symm)).1 h).1
  rw [Pb_floor.1] at this
  exact absurd this (by norm_num)

example : Pb.tumorEffect 2 (fun _ => 11 / 10) = 231 / 50 ∧
    Pb.tumorEffect 2 (two 1 (11 / 10)) = 431 / 100 := by
  norm_num [Params.tumorEffect, two, Fin.sum_univ_two, Pb, mk]

end Boundary

section Hyper

/-- Hyperfractionation: `α_T / β_T = 2 > 1 = α₀ / (β₀ δ)`, `d_max = 3`, `γ_OAR = 693/50`. -/
noncomputable def Ph : Params := mk 2 1 3 (693 / 50) two_pos one_pos (by norm_num) (by norm_num)

lemma Ph_omega : 0 < Ph.omega := by norm_num [Params.omega, Ph, mk]

lemma Ph_lambda0 : Ph.lambda0 = 231 / 200 := by
  rw [Params.lambda0, max_eq_right] <;> norm_num [Params.phi0, Ph, mk]

lemma Ph_floor : ⌊Ph.lambda0⌋₊ = 1 ∧ ⌊Ph.rho0⌋₊ = 6 := by
  rw [Ph_lambda0]
  constructor <;> rw [Nat.floor_eq_iff (by norm_num [Params.rho0, Params.phi0, Ph, mk])] <;>
    norm_num [Params.rho0, Params.phi0, Ph, mk]

lemma Ph_fl : ⌊Ph.lambda0⌋₊ < ⌊Ph.rho0⌋₊ := by rw [Ph_floor.1, Ph_floor.2]; norm_num

lemma Ph_equalDose : Ph.equalDose 6 = 11 / 10 := by
  have h := Ph.mul_phi0_equalDose (N := 6) (by norm_num)
  have h0 := Ph.equalDose_nonneg (N := 6) (by norm_num)
  norm_num [Params.phi0, Ph, mk] at h h0 ⊢
  nlinarith [sq_nonneg (Ph.equalDose 6 - 11 / 10)]

/-- The unique solution is six equal fractions of `d̄₀(6) = 11/10`. -/
lemma Ph_opt : Ph.IsOptimal 6 (fun _ => 11 / 10) := by
  have h := (Ph.isOptimal_iff_of_omega_pos Ph_fl Ph_omega
    (N := 6) (d := fun _ => Ph.equalDose ⌊Ph.rho0⌋₊)).2 ⟨Ph_floor.2.symm, fun _ => rfl⟩
  rwa [Ph_floor.2, Ph_equalDose] at h

lemma Ph_value : Ph.tumorEffect 6 (fun _ => 11 / 10) = 1023 / 50 := by
  norm_num [Params.tumorEffect, Ph, mk]

/-- One fraction at `d_max` is feasible but strictly worse (`15 < 20.46`). -/
example : Ph.Feasible 1 (fun _ => 3) ∧ Ph.tumorEffect 1 (fun _ => 3) = 15 := by
  refine ⟨⟨le_rfl, fun _ => ?_, ?_⟩, ?_⟩ <;> norm_num [Params.oarEffect, Params.tumorEffect, Ph, mk]

/-- Three equal fractions of `17/10` are feasible but strictly worse (`18.87 < 20.46`). -/
example : Ph.Feasible 3 (fun _ => 17 / 10) ∧ Ph.tumorEffect 3 (fun _ => 17 / 10) = 1887 / 100 := by
  refine ⟨⟨by norm_num, fun _ => ?_, ?_⟩, ?_⟩ <;>
    norm_num [Params.oarEffect, Params.tumorEffect, Ph, mk]

/-- An unequal schedule of six fractions is feasible but strictly worse (`18.84 < 20.46`) and is
not optimal. -/
example : Ph.Feasible 6 ![1, 1, 1, 1, 1, 6 / 5] ∧
    Ph.tumorEffect 6 ![1, 1, 1, 1, 1, 6 / 5] = 471 / 25 ∧
    ¬ Ph.IsOptimal 6 ![1, 1, 1, 1, 1, 6 / 5] := by
  refine ⟨⟨by norm_num, fun i => ?_, ?_⟩, ?_, fun h => ?_⟩
  · fin_cases i <;> norm_num [Ph, mk]
  · norm_num [Params.oarEffect, Fin.sum_univ_succ, Ph, mk]
  · norm_num [Params.tumorEffect, Fin.sum_univ_succ, Ph, mk]
  · have := ((Ph.isOptimal_iff_of_omega_pos Ph_fl Ph_omega).1 h).2 0
    rw [Ph_floor.2, Ph_equalDose] at this
    norm_num at this

/-- The identity `E_T = β_T / (β₀ δ²) E_OAR + β_T ω_δ ∑ dᵢ` on a concrete schedule. -/
example : Ph.tumorEffect 2 (two 1 2) =
    Ph.βT / (Ph.β0 * Ph.δ ^ 2) * Ph.oarEffect 2 (two 1 2) + Ph.βT * Ph.omega * (1 + 2) := by
  rw [Ph.tumorEffect_eq]
  norm_num [two, Fin.sum_univ_two]

end Hyper

section HypoCeil

/-- Hypofractionation where the `⌈λ₀⌉` candidate wins: `α_T / β_T = 1/2 < 1`, `d_max = 3`,
`γ_OAR = 316/25`. -/
noncomputable def Pc : Params := mk 1 2 3 (316 / 25) one_pos two_pos (by norm_num) (by norm_num)

lemma Pc_omega : Pc.omega < 0 := by norm_num [Params.omega, Pc, mk]

lemma Pc_lambda0 : Pc.lambda0 = 79 / 75 := by
  rw [Params.lambda0, max_eq_right] <;> norm_num [Params.phi0, Pc, mk]

lemma Pc_floor : ⌊Pc.lambda0⌋₊ = 1 ∧ ⌈Pc.lambda0⌉₊ = 2 ∧ ⌊Pc.rho0⌋₊ = 6 := by
  rw [Pc_lambda0]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  · rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  · rw [Nat.floor_eq_iff (by norm_num [Params.rho0, Params.phi0, Pc, mk])]
    norm_num [Params.rho0, Params.phi0, Pc, mk]

lemma Pc_fl : ⌊Pc.lambda0⌋₊ < ⌊Pc.rho0⌋₊ := by rw [Pc_floor.1, Pc_floor.2.2]; norm_num

lemma Pc_K : Pc.minDoseCount 2 = 1 := by
  rw [Params.minDoseCount, Nat.floor_eq_iff (by norm_num [Params.phi0, Pc, mk])]
  norm_num [Params.phi0, Pc, mk]

lemma Pc_dstar : Pc.intermediateDose 2 = 14 / 5 := by
  obtain ⟨-, -, h, h1, -⟩ := Pc.feasible_hypoSchedule Pc_fl
  rw [Pc_floor.2.1] at h h1
  rw [Pc_K] at h
  norm_num [Params.phi0, Pc, mk] at h h1 ⊢
  nlinarith [sq_nonneg (Pc.intermediateDose 2 - 14 / 5)]

lemma Pc_hypo : Pc.hypoSchedule 2 = two 1 (14 / 5) := by
  funext i
  fin_cases i
  · simp [Params.hypoSchedule, Pc_K, two]
    norm_num [Pc, mk]
  · simp [Params.hypoSchedule, Pc_K, Pc_dstar, two]

/-- The `⌈λ₀⌉ = 2` schedule `(d_min, d*) = (1, 14/5)`, with `K = 1`, has tumor effect `21.48`;
one fraction at `d_max` has `21`. -/
lemma Pc_values : Pc.tumorEffect 2 (two 1 (14 / 5)) = 537 / 25 ∧
    Pc.tumorEffect 1 (fun _ => Pc.dmax) = 21 := by
  norm_num [Params.tumorEffect, two, Fin.sum_univ_two, Pc, mk]

/-- Theorem 8 iii): the schedule `(1, 14/5)` solves the problem. -/
lemma Pc_opt : Pc.IsOptimal 2 (two 1 (14 / 5)) := by
  have h := Pc.isOptimal_hypoSchedule_of_omega_neg Pc_fl Pc_omega (fun _ => by
    rw [Pc_floor.1, Pc_floor.2.1, Pc_hypo, Pc_values.1, Pc_values.2]; norm_num)
  rwa [Pc_floor.2.1, Pc_hypo] at h

/-- Hypofractionation beats hyperfractionation: six equal fractions of `103/100` are feasible
with tumor effect `18.9108 < 21.48`, and one fraction at `d_max` is not optimal. -/
example : Pc.Feasible 6 (fun _ => 103 / 100) ∧
    Pc.tumorEffect 6 (fun _ => 103 / 100) = 472770 / 25000 ∧
    ¬ Pc.IsOptimal 1 (fun _ => Pc.dmax) := by
  refine ⟨⟨by norm_num, fun _ => ?_, ?_⟩, ?_, fun h => ?_⟩
  · norm_num [Pc, mk]
  · norm_num [Params.oarEffect, Pc, mk]
  · norm_num [Params.tumorEffect, Pc, mk]
  · have := h.2 2 _ Pc_opt.1
    rw [Pc_values.1, Pc_values.2] at this
    norm_num at this

/-- Every schedule of six fractions at `d_min` is feasible and beaten. -/
example : Pc.Feasible 6 (fun _ => 1) ∧ Pc.tumorEffect 6 (fun _ => 1) = 18 := by
  refine ⟨⟨by norm_num, fun _ => ?_, ?_⟩, ?_⟩ <;>
    norm_num [Params.oarEffect, Params.tumorEffect, Pc, mk]

end HypoCeil

section HypoFloor

/-- Hypofractionation where the `⌊λ₀⌋` candidate wins: as `Pc` but `γ_OAR = 197/16`. -/
noncomputable def Pf : Params := mk 1 2 3 (197 / 16) one_pos two_pos (by norm_num) (by norm_num)

lemma Pf_omega : Pf.omega < 0 := by norm_num [Params.omega, Pf, mk]

lemma Pf_lambda0 : Pf.lambda0 = 197 / 192 := by
  rw [Params.lambda0, max_eq_right] <;> norm_num [Params.phi0, Pf, mk]

lemma Pf_floor : ⌊Pf.lambda0⌋₊ = 1 ∧ ⌈Pf.lambda0⌉₊ = 2 ∧ ⌊Pf.rho0⌋₊ = 6 := by
  rw [Pf_lambda0]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  · rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  · rw [Nat.floor_eq_iff (by norm_num [Params.rho0, Params.phi0, Pf, mk])]
    norm_num [Params.rho0, Params.phi0, Pf, mk]

lemma Pf_fl : ⌊Pf.lambda0⌋₊ < ⌊Pf.rho0⌋₊ := by rw [Pf_floor.1, Pf_floor.2.2]; norm_num

lemma Pf_K : Pf.minDoseCount 2 = 1 := by
  rw [Params.minDoseCount, Nat.floor_eq_iff (by norm_num [Params.phi0, Pf, mk])]
  norm_num [Params.phi0, Pf, mk]

lemma Pf_dstar : Pf.intermediateDose 2 = 11 / 4 := by
  obtain ⟨-, -, h, h1, -⟩ := Pf.feasible_hypoSchedule Pf_fl
  rw [Pf_floor.2.1] at h h1
  rw [Pf_K] at h
  norm_num [Params.phi0, Pf, mk] at h h1 ⊢
  nlinarith [sq_nonneg (Pf.intermediateDose 2 - 11 / 4)]

lemma Pf_hypo : Pf.hypoSchedule 2 = two 1 (11 / 4) := by
  funext i
  fin_cases i
  · simp [Params.hypoSchedule, Pf_K, two]
    norm_num [Pf, mk]
  · simp [Params.hypoSchedule, Pf_K, Pf_dstar, two]

/-- Theorem 8 i): one fraction at `d_max` (tumor effect `21`) beats the `⌈λ₀⌉` schedule
`(1, 11/4)` (tumor effect `20.875`) and solves the problem. -/
example : Pf.IsOptimal 1 (fun _ => Pf.dmax) ∧ ¬ Pf.IsOptimal 2 (two 1 (11 / 4)) := by
  have hv : Pf.tumorEffect 2 (two 1 (11 / 4)) = 167 / 8 ∧
      Pf.tumorEffect 1 (fun _ => Pf.dmax) = 21 := by
    norm_num [Params.tumorEffect, two, Fin.sum_univ_two, Pf, mk]
  have hfeas : Pf.Feasible 1 (fun _ => Pf.dmax) := by
    refine ⟨le_rfl, fun _ => ⟨Pf.dmin_lt_dmax.le, le_rfl⟩, ?_⟩
    norm_num [Params.oarEffect, Pf, mk]
  have hopt : Pf.IsOptimal 1 (fun _ => Pf.dmax) := by
    have h := Pf.isOptimal_floor_of_omega_neg Pf_fl Pf_omega (by rw [Pf_floor.1]; exact hfeas)
      (by rw [Pf_floor.1, Pf_floor.2.1, Pf_hypo, hv.1, hv.2]; norm_num)
    rwa [Pf_floor.1] at h
  refine ⟨hopt, fun h => ?_⟩
  have := h.2 1 _ hfeas
  rw [hv.1, hv.2] at this
  norm_num at this

end HypoFloor

/-- At `α_T = 7/6`, one maximal dose and both orders of the two-dose schedule tie. -/
example :
    let T := { Pf with αT := 7 / 6, αT_pos := by norm_num }
    T.IsOptimal 1 (fun _ => 3) ∧ T.IsOptimal 2 (two 1 (11 / 4)) ∧
      T.IsOptimal 2 (two (11 / 4) 1) := by
  intro T
  obtain ⟨-, -, -, -, hneg, -⟩ := T.optimal_fractionation le_rfl
    (by norm_num [Params.rho0, Params.phi0, T, Pf, mk])
  obtain ⟨-, -, -, -, -, -, -, hp, ht⟩ := hneg Pf_fl (by norm_num [Params.omega, T, Pf, mk])
  rw [show ⌊T.lambda0⌋₊ = 1 from Pf_floor.1, show ⌈T.lambda0⌉₊ = 2 from Pf_floor.2.1,
    show T.hypoSchedule 2 = _ from Pf_hypo] at ht hp
  have he : T.tumorEffect 1 (fun _ => T.dmax) = T.tumorEffect 2 (two 1 (11 / 4)) := by
    norm_num [Params.tumorEffect, two, Fin.sum_univ_two, T, Pf, mk]
  obtain ⟨hf, hc⟩ := ht he
  have hs : two 1 (11 / 4) ∘ Equiv.swap (0 : Fin 2) 1 = two (11 / 4) 1 := by
    funext i
    fin_cases i <;> simp [two]
  exact ⟨hf, hc, hs ▸ (hp (Equiv.swap 0 1)).mpr (fun _ => he.le)⟩

/-- With the same budget and bounds, raising `α_T` from `1` to `3/2` changes the only optimal
count from one to two, although `ω` remains negative. -/
example :
    let Q := { Pf with αT := 3 / 2, αT_pos := by norm_num }
    (∀ {N d}, Pf.IsOptimal N d → N = 1) ∧ (∀ {N d}, Q.IsOptimal N d → N = 2) := by
  intro Q
  have hρ : 2 ≤ Pf.rho0 := by norm_num [Params.rho0, Params.phi0, Pf, mk]
  obtain ⟨-, -, -, -, -, -, -, hP⟩ := Pf.optimal_fractionation le_rfl hρ
  obtain ⟨-, -, -, -, -, -, -, hQ⟩ := Q.optimal_fractionation le_rfl hρ
  have hω : Q.omega < 0 := by norm_num [Params.omega, Q, Pf, mk]
  constructor
  · intro N d h
    rcases hP Pf_omega h with ⟨he, -⟩ | ⟨-, hc⟩
    · exact he.trans Pf_floor.1
    rw [Pf_floor.2.1, Pf_hypo] at hc
    have hf : Pf.Feasible 1 (fun _ => 3) := by
      refine ⟨le_rfl, fun _ => ?_, ?_⟩ <;> norm_num [Params.oarEffect, Pf, mk]
    have := hc.2 _ _ hf
    norm_num [Params.tumorEffect, two, Fin.sum_univ_two, Pf, mk] at this
  · intro N d h
    rcases hQ hω h with ⟨-, hf⟩ | ⟨he, -⟩
    · rw [show ⌊Q.lambda0⌋₊ = 1 from Pf_floor.1] at hf
      have hc := (Pf.feasible_hypoSchedule Pf_fl).1
      rw [Pf_floor.2.1, Pf_hypo] at hc
      have := hf.2 2 (two 1 (11 / 4)) hc
      norm_num [Params.tumorEffect, two, Fin.sum_univ_two, Q, Pf, mk] at this
    · exact he.trans Pf_floor.2.1

/-- When even one maximal dose exceeds the budget, the ceiling schedule wins without a
comparison with that infeasible treatment. -/
example :
    let Q := mk 1 2 3 6 one_pos two_pos (by norm_num) (by norm_num)
    ¬ Q.Feasible 1 (fun _ => 3) ∧ Q.IsOptimal 1 (Q.hypoSchedule 1) := by
  intro Q
  have hl : Q.lambda0 = 1 := by norm_num [Params.lambda0, Params.phi0, Q, mk]
  have hr : Q.rho0 = 3 := by norm_num [Params.rho0, Params.phi0, Q, mk]
  have hn : ¬ Q.Feasible 1 (fun _ => 3) := fun h => by
    have := h.2.2
    norm_num [Params.oarEffect, Q, mk] at this
  obtain ⟨-, -, -, -, hneg, -⟩ := Q.optimal_fractionation le_rfl (by rw [hr]; norm_num)
  rw [hl, hr, Nat.floor_one, Nat.ceil_one] at hneg
  obtain ⟨-, -, -, -, -, -, -, hp, -⟩ := hneg (by norm_num) (by norm_num [Params.omega, Q, mk])
  exact ⟨hn, (hp (Equiv.refl _)).mpr fun h => (hn h).elim⟩

section HypoExact

/-- Theorem 8 ii): as `Pc` but `γ_OAR = 14`, so `(2 φ₀ d_max - γ_OAR) / (φ₀ d_max - φ₀ d_min) = 1`
is an integer and the `⌈λ₀⌉ = 2` schedule is `(d_min, d_max) = (1, 3)`. -/
noncomputable def Pe : Params := mk 1 2 3 14 one_pos two_pos (by norm_num) (by norm_num)

lemma Pe_K : Pe.minDoseCount 2 = 1 := by
  rw [Params.minDoseCount, Nat.floor_eq_iff (by norm_num [Params.phi0, Pe, mk])]
  norm_num [Params.phi0, Pe, mk]

example : Pe.intermediateDose 2 = 3 ∧ Pe.hypoSchedule 2 = two 1 3 ∧
    Pe.tumorEffect 2 (two 1 3) = 24 := by
  have hd : Pe.intermediateDose 2 = Pe.dmax :=
    Pe.intermediateDose_eq_dmax (by rw [Pe_K]; norm_num [Params.phi0, Pe, mk])
  refine ⟨by rw [hd]; rfl, ?_, by norm_num [Params.tumorEffect, two, Fin.sum_univ_two, Pe, mk]⟩
  funext i
  fin_cases i
  · simp [Params.hypoSchedule, Pe_K, two]
    norm_num [Pe, mk]
  · simp [Params.hypoSchedule, Pe_K, hd, two]
    norm_num [Pe, mk]

end HypoExact

section OmegaZero

/-- `ω_δ = 0`: `α_T / β_T = 1 = α₀ / (β₀ δ)`, `d_max = 3`, `γ_OAR = 316/25`. -/
noncomputable def Pz : Params := mk 1 1 3 (316 / 25) one_pos one_pos (by norm_num) (by norm_num)

lemma Pz_omega : Pz.omega = 0 := by norm_num [Params.omega, Pz, mk]

lemma Pz_fl : ⌊Pz.lambda0⌋₊ < ⌊Pz.rho0⌋₊ := by
  have h1 : Pz.lambda0 = 79 / 75 := by
    rw [Params.lambda0, max_eq_right] <;> norm_num [Params.phi0, Pz, mk]
  have h2 : ⌊Pz.rho0⌋₊ = 6 := by
    rw [Nat.floor_eq_iff (by norm_num [Params.rho0, Params.phi0, Pz, mk])]
    norm_num [Params.rho0, Params.phi0, Pz, mk]
  rw [h1, h2, Nat.floor_lt (by norm_num)]; norm_num

/-- Every feasible schedule exhausting the budget is optimal, in either order of its doses, and a
schedule below the budget is not. -/
example : Pz.IsOptimal 2 (two 1 (14 / 5)) ∧ Pz.IsOptimal 2 (two (14 / 5) 1) ∧
    ¬ Pz.IsOptimal 2 (two 1 1) := by
  refine ⟨(Pz.isOptimal_iff_of_omega_eq_zero Pz_fl Pz_omega).2 ⟨⟨by norm_num, fun i => ?_, ?_⟩, ?_⟩,
    (Pz.isOptimal_iff_of_omega_eq_zero Pz_fl Pz_omega).2 ⟨⟨by norm_num, fun i => ?_, ?_⟩, ?_⟩,
    fun h => ?_⟩
  · fin_cases i <;> norm_num [two, Pz, mk]
  · norm_num [Params.oarEffect, two, Fin.sum_univ_two, Pz, mk]
  · norm_num [Params.oarEffect, two, Fin.sum_univ_two, Pz, mk]
  · fin_cases i <;> norm_num [two, Pz, mk]
  · norm_num [Params.oarEffect, two, Fin.sum_univ_two, Pz, mk]
  · norm_num [Params.oarEffect, two, Fin.sum_univ_two, Pz, mk]
  · have := ((Pz.isOptimal_iff_of_omega_eq_zero Pz_fl Pz_omega).1 h).2
    norm_num [Params.oarEffect, two, Fin.sum_univ_two, Pz, mk] at this

/-- Equal schedules with `⌈λ₀⌉ = 2 ≤ N ≤ 6 = ⌊ρ₀⌋` are optimal. -/
example : Pz.IsOptimal 4 (fun _ => Pz.equalDose 4) := by
  refine Pz.isOptimal_equalDose_of_omega_eq_zero Pz_omega ?_ ?_
  · rw [Nat.ceil_le]
    rw [Params.lambda0, max_eq_right] <;> norm_num [Params.phi0, Pz, mk]
  · rw [Nat.le_floor_iff (by norm_num [Params.rho0, Params.phi0, Pz, mk])]
    norm_num [Params.rho0, Params.phi0, Pz, mk]

/-- `ω_δ = 0` outside the regime `⌊λ₀⌋ < ⌊ρ₀⌋` of Proposition 3: `α_T = β_T = 1`,
`d_max = 11/10` and `γ_OAR = 231/50 = 2 φ₀ d_max`, so `λ₀ = 2` and `ρ₀ = 231/100`. -/
noncomputable def Pzb : Params :=
  mk 1 1 (11 / 10) (231 / 50) one_pos one_pos (by norm_num) (by norm_num)

/-- Two fractions at `d_max` exhaust the budget, so they are optimal although `⌊λ₀⌋ = ⌊ρ₀⌋`. -/
example : ⌊Pzb.lambda0⌋₊ = 2 ∧ ⌊Pzb.rho0⌋₊ = 2 ∧ Pzb.IsOptimal 2 (fun _ => 11 / 10) := by
  refine ⟨?_, ?_, Pzb.isOptimal_of_omega_eq_zero ?_ ⟨by norm_num, fun _ => ?_, ?_⟩ ?_⟩
  · have h : Pzb.lambda0 = 2 := by
      rw [Params.lambda0, max_eq_right] <;> norm_num [Params.phi0, Pzb, mk]
    rw [h]; norm_num
  · rw [Nat.floor_eq_iff (by norm_num [Params.rho0, Params.phi0, Pzb, mk])]
    norm_num [Params.rho0, Params.phi0, Pzb, mk]
  · norm_num [Params.omega, Pzb, mk]
  · norm_num [Pzb, mk]
  · norm_num [Params.oarEffect, Pzb, mk]
  · norm_num [Params.oarEffect, Pzb, mk]

end OmegaZero

section Corollary

/-- Raising the OAR budget from `316/25` to `693/50` keeps the hyperfractionated count monotone. -/
example : ⌊Pc.rho0⌋₊ ≤ ⌊Ph.rho0⌋₊ :=
  Params.floor_rho0_mono (by norm_num [Pc, Ph, mk]) le_rfl le_rfl le_rfl le_rfl

example : ⌊Pf.lambda0⌋₊ ≤ ⌊Pc.lambda0⌋₊ ∧ ⌈Pf.lambda0⌉₊ ≤ ⌈Pc.lambda0⌉₊ :=
  Params.floor_ceil_lambda0_mono (by norm_num [Pc, Pf, mk]) le_rfl le_rfl le_rfl le_rfl

end Corollary

end DomainsTest.Biology.CancerGenomics.RadiotherapyFractionation

end
