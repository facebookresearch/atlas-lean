/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Glioblastoma and immune checkpoint dynamics

The glioblastoma–immune vector field, its unique tumour-free equilibrium and the dependence
of the equilibrium T-cell count on activation, death and checkpoint inhibition.
-/

public section

namespace Domains.Biology.Dynamics.GlioblastomaImmune

/-- **Glioblastoma–immune vector field.** The coordinates $(C,T,M)$ count glioma cells,
activated T cells and myeloid-derived suppressor cells. For real parameters the rates are
$λ_C C(1-C/C_{max})-ηTC$, $(a_T+s_T TC)/(1+ρ T(T+ε_C C))-rTM-d_T T$ and
$s_M C+α C/(q+C)-d_M M$, respectively. Division by zero gives zero; for positive parameters
and nonnegative cell counts all denominators are positive.

Source: [H. G. Anderson et al., *Global stability and parameter analysis reinforce therapeutic
targets of PD-L1-PD-1 and MDSCs for glioblastoma* (§2, equation (1))
(not read; unverified)][anderson2024glioblastoma]. -/
noncomputable abbrev field (lam cMax η aT sT ρ εC r dT sM α q dM : ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let C := x 0
  let T := x 1
  let M := x 2
  ![lam * C * (1 - C / cMax) - η * T * C,
    (aT + sT * T * C) / (1 + ρ * T * (T + εC * C)) - r * T * M - dT * T,
    sM * C + α * C / (q + C) - dM * M]

private theorem level_strictMono {d ρ : ℝ} (hd : 0 < d) (hρ : 0 < ρ) :
    StrictMono (fun u : ℝ => d * ρ * u ^ 3 + d * u) := by
  intro x y hxy
  have hcube : x ^ 3 < y ^ 3 := (show Odd 3 from ⟨1, rfl⟩).strictMono_pow hxy
  exact add_lt_add (mul_lt_mul_of_pos_left hcube (mul_pos hd hρ)) (mul_lt_mul_of_pos_left hxy hd)

/-- **Tumour-free equilibrium and parameter dependence.** For positive parameters there is a
unique positive root $t$ of $d_T ρ t^3 + d_T t = a_T$. Among all real states, precisely
$(0,t,0)$ has zero glioma count and zero vector field. Compared with $t$, the positive root is
strictly larger after increasing $a_T$, and strictly smaller after increasing either $d_T$ or
$ρ$, with the other parameters fixed. The model's positivity assumptions on $λ_C,C_{max},η$,
$s_T,ε_C,r,s_M,α,q$ are retained although their values do not affect the equilibrium algebra.

Source: [H. G. Anderson et al., *Global stability and parameter analysis reinforce therapeutic
targets of PD-L1-PD-1 and MDSCs for glioblastoma* (§2, equation (1) and Theorems 1–4)
(not read; unverified)][anderson2024glioblastoma]. -/
theorem tumourFree_equilibrium (lam cMax η aT sT ρ εC r dT sM α q dM : ℝ)
    (_hlam : 0 < lam) (_hcMax : 0 < cMax) (_hη : 0 < η) (haT : 0 < aT) (_hsT : 0 < sT)
    (hρ : 0 < ρ) (_hεC : 0 < εC) (_hr : 0 < r) (hdT : 0 < dT) (_hsM : 0 < sM)
    (_hα : 0 < α) (_hq : 0 < q) (hdM : 0 < dM) :
    let F := field lam cMax η aT sT ρ εC r dT sM α q dM
    ∃ t : ℝ, 0 < t ∧ dT * ρ * t ^ 3 + dT * t = aT ∧
      (∀ u : ℝ, 0 < u → dT * ρ * u ^ 3 + dT * u = aT → u = t) ∧
      (∀ x, x 0 = 0 ∧ F x = 0 ↔ x = ![0, t, 0]) ∧
      (∀ a u : ℝ, aT < a → 0 < u → dT * ρ * u ^ 3 + dT * u = a → t < u) ∧
      (∀ d u : ℝ, dT < d → 0 < u → d * ρ * u ^ 3 + d * u = aT → u < t) ∧
      (∀ b u : ℝ, ρ < b → 0 < u → dT * b * u ^ 3 + dT * u = aT → u < t) := by
  let f := fun u : ℝ => dT * ρ * u ^ 3 + dT * u
  have hmono : StrictMono f := level_strictMono hdT hρ
  have hzero : f 0 < aT := by simpa [f] using haT
  have hhi : aT ≤ f (aT / dT) := by
    dsimp [f]
    rw [mul_div_cancel₀ aT hdT.ne']
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (div_nonneg haT.le hdT.le)
    (show Continuous f from by unfold f; fun_prop).continuousOn ⟨hzero.le, hhi⟩
  have htpos := hmono.lt_iff_lt.mp (hzero.trans_eq ht.symm)
  have hbalance (u : ℝ) : aT / (1 + ρ * u * u) - dT * u = 0 ↔ f u = aT := by
    have hden : 0 < 1 + ρ * u * u := by rw [mul_assoc, ← sq]; positivity
    rw [sub_eq_zero, div_eq_iff hden.ne', eq_comm]
    unfold f
    ring_nf
  refine ⟨t, htpos, ht, fun u _ hu => hmono.injective (hu.trans ht.symm), ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨hC, hx⟩
      have hM : x 2 = 0 := by
        have h := congrFun hx 2
        simpa [field, hC, hdM.ne'] using h
      have hT : x 1 = t := by
        apply hmono.injective
        rw [ht, ← hbalance]
        simpa [field, hC, hM] using congrFun hx 1
      funext i
      fin_cases i <;> simp [hC, hT, hM]
    · rintro rfl
      refine ⟨rfl, ?_⟩
      funext i
      fin_cases i <;> simp [field, (hbalance t).mpr ht]
  · intro a u ha _ hu
    exact hmono.lt_iff_lt.mp (ht.trans_lt (ha.trans_eq hu.symm))
  · intro d u hd hu heq
    apply hmono.lt_iff_lt.mp
    rw [ht, ← heq]
    exact add_lt_add (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hd hρ) (by positivity))
      (mul_lt_mul_of_pos_right hd hu)
  · intro b u hb hu heq
    apply hmono.lt_iff_lt.mp
    rw [ht, ← heq]
    exact add_lt_add_left (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hb hdT)
      (pow_pos hu 3)) _

end Domains.Biology.Dynamics.GlioblastomaImmune
