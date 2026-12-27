/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Logistic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Structural non-identifiability of logistic growth with harvesting

The logistic model with a linear sink (harvesting),
`dC/dt = λC(1 - C/K) - dC` with `C(0) = C₀`, reduces with `Λ = λ - d` and `κ = KΛ/λ`
to the logistic equation `dC/dt = ΛC(1 - C/κ)`, whose explicit solution
(`MathlibExt.Biology.Dynamics.Logistic.logistic`) is
`C(t) = κC₀/(C₀ + (κ - C₀)e^{-Λt})`. Every forward solution of the harvested initial
value problem equals this trajectory. The trajectory sees `(λ, d, K)` only through
`(Λ, κ)`: it is constant on the curves `(μ, μ - Λ, κμ/Λ)`, so `λ, d, K` are not
structurally identifiable from noise-free observations of `C`, while `(Λ, κ)` is
identifiable from three distinct observation times when `C` is not constant. The
long-time behaviour is `C(t) → κ` if `λ > d` and `C(t) → 0` if `λ < d`.

This module proves `logistic_harvesting_nonidentifiable`, the full proposition, with the
trajectory `harvestTraj` defined from the proved logistic solution.

Sources: M. J. Simpson and O. J. Maclaren, "Making predictions using poorly identified
mathematical models", Bull. Math. Biol. (2024), doi:10.1007/s11538-024-01294-0,
PMCID PMC11129983, equations (3)-(5) and Section 2.2.
-/

@[expose] public section

namespace WantedExt.Biology.LogisticHarvestingNonidentifiabilityWanted

open Filter
open scoped Topology
open MathlibExt.Biology.Dynamics.Logistic (logistic)

/-- **Harvested logistic trajectory.** The explicit logistic solution `logistic Λ κ C₀`
(`MathlibExt.Biology.Dynamics.Logistic.logistic`) with `Λ = λ - d` and `κ = KΛ/λ`. For
`λ, K, C₀ > 0` and real `d ≠ λ`, `logistic_harvesting_nonidentifiable` states (not proved
here) that it is the trajectory of `dC/dt = λC(1 - C/K) - dC`, `C(0) = C₀`; Simpson and
Maclaren (2024), Eq. (3), take the harvesting case `λ, d > 0`. -/
noncomputable def harvestTraj (lam d K C₀ : ℝ) : ℝ → ℝ :=
  logistic (lam - d) (K * (lam - d) / lam) C₀

/-- `Λ = λ - d` is nonzero since `λ ≠ d`. -/
private theorem lambda_ne_zero {lam d Λ : ℝ} (hne : lam ≠ d) (hΛ : Λ = lam - d) :
    Λ ≠ 0 := by
  rw [hΛ]
  exact sub_ne_zero.mpr hne

/-- `κ = KΛ/λ` is nonzero for positive `K`, `λ` and `λ ≠ d`. -/
private theorem kappa_ne_zero {lam d K Λ κ : ℝ} (hlam : 0 < lam) (hK : 0 < K)
    (hne : lam ≠ d) (hΛ : Λ = lam - d) (hκ : κ = K * Λ / lam) : κ ≠ 0 := by
  rw [hκ]
  exact div_ne_zero (mul_ne_zero hK.ne' (lambda_ne_zero hne hΛ)) hlam.ne'

/-- `κ = KΛ/λ` is positive when `Λ > 0`. -/
private theorem kappa_pos_of_pos {lam K Λ κ : ℝ} (hlam : 0 < lam) (hK : 0 < K)
    (hΛpos : 0 < Λ) (hκ : κ = K * Λ / lam) : 0 < κ := by
  rw [hκ]
  exact div_pos (mul_pos hK hΛpos) hlam

/-- `κ = KΛ/λ` is negative when `Λ < 0`. -/
private theorem kappa_neg_of_neg {lam K Λ κ : ℝ} (hlam : 0 < lam) (hK : 0 < K)
    (hΛneg : Λ < 0) (hκ : κ = K * Λ / lam) : κ < 0 := by
  rw [hκ]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hK hΛneg) hlam

/-- The harvested vector field is the logistic vector field of rate `Λ` and capacity `κ`. -/
private theorem harvest_field_eq {lam d K Λ κ : ℝ} (C : ℝ) (hlam : 0 < lam)
    (hK : 0 < K) (hne : lam ≠ d) (hΛ : Λ = lam - d) (hκ : κ = K * Λ / lam) :
    lam * C * (1 - C / K) - d * C = Λ * C * (1 - C / κ) := by
  have hsub : lam - d ≠ 0 := sub_ne_zero.mpr hne
  have hB : K * (lam - d) / lam ≠ 0 :=
    div_ne_zero (mul_ne_zero hK.ne' hsub) hlam.ne'
  rw [hκ, hΛ]
  field_simp
  ring

/-- The harvested trajectory is the logistic solution of rate `Λ` and capacity `κ`. -/
private theorem harvest_traj_eq {lam d K C₀ Λ κ : ℝ} (hΛ : Λ = lam - d)
    (hκ : κ = K * Λ / lam) : harvestTraj lam d K C₀ = logistic Λ κ C₀ := by
  unfold harvestTraj
  rw [← hΛ, ← hκ]

/-- Closed form of the logistic solution, valid for all parameters: both denominators
vanish together since they differ by the nonzero factor `exp (Λ * t)`. -/
private theorem logistic_eq_div_form (Λ κ C₀ t : ℝ) :
    logistic Λ κ C₀ t = κ * C₀ / (C₀ + (κ - C₀) * Real.exp (-(Λ * t))) := by
  unfold logistic
  set e := Real.exp (Λ * t) with he
  set f := Real.exp (-(Λ * t)) with hf
  have hef : e * f = 1 := by
    rw [he, hf, ← Real.exp_add]
    simp
  have hfe : f * e = 1 := by
    rw [mul_comm]
    exact hef
  have hD : κ + C₀ * (e - 1) = (C₀ + (κ - C₀) * f) * e := by
    linear_combination (-(κ - C₀)) * hfe
  have he0 : e ≠ 0 := (Real.exp_pos _).ne'
  by_cases hD2 : C₀ + (κ - C₀) * f = 0
  · have hD0 : κ + C₀ * (e - 1) = 0 := by
      rw [hD, hD2, zero_mul]
    rw [hD0, hD2, div_zero, div_zero]
  · have hD1 : (C₀ + (κ - C₀) * f) * e ≠ 0 := mul_ne_zero hD2 he0
    rw [hD]
    field_simp

/-- For `t ≥ 0` the logistic denominator is nonzero: positive if `Λ > 0` (via
`logistic_denom_pos`), negative if `Λ < 0` (since then `κ < 0` and `exp (Λ * t) ≤ 1`). -/
private theorem logistic_denom_ne {lam d K C₀ Λ κ t : ℝ} (hlam : 0 < lam)
    (hK : 0 < K) (hne : lam ≠ d) (hC₀ : 0 < C₀) (hΛ : Λ = lam - d)
    (hκ : κ = K * Λ / lam) (ht : 0 ≤ t) :
    κ + C₀ * (Real.exp (Λ * t) - 1) ≠ 0 := by
  have hΛne : Λ ≠ 0 := lambda_ne_zero hne hΛ
  rcases lt_or_gt_of_ne hΛne with hΛneg | hΛpos
  · have hκneg : κ < 0 := kappa_neg_of_neg hlam hK hΛneg hκ
    have hΛt : Λ * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hΛneg.le ht
    have hexp : Real.exp (Λ * t) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr hΛt
    have hle : C₀ * (Real.exp (Λ * t) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hC₀.le (sub_nonpos.mpr hexp)
    have hlt : κ + C₀ * (Real.exp (Λ * t) - 1) < 0 := by linarith
    exact hlt.ne
  · have hκpos : 0 < κ := kappa_pos_of_pos hlam hK hΛpos hκ
    have h := MathlibExt.Biology.Dynamics.Logistic.logistic_denom_pos hκpos hC₀
      (Or.inl (mul_nonneg hΛpos.le ht))
    exact h.ne'

/-- The closed-form denominator is nonzero whenever the logistic denominator is. -/
private theorem logistic_denom_two_ne {C₀ Λ κ t : ℝ}
    (hden : κ + C₀ * (Real.exp (Λ * t) - 1) ≠ 0) :
    C₀ + (κ - C₀) * Real.exp (-(Λ * t)) ≠ 0 := by
  have he : Real.exp (Λ * t) * Real.exp (-(Λ * t)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hfe : Real.exp (-(Λ * t)) * Real.exp (Λ * t) = 1 := by
    rw [mul_comm]
    exact he
  have hD : κ + C₀ * (Real.exp (Λ * t) - 1)
      = (C₀ + (κ - C₀) * Real.exp (-(Λ * t))) * Real.exp (Λ * t) := by
    linear_combination (-(κ - C₀)) * hfe
  intro hcon
  apply hden
  rw [hD, hcon, zero_mul]

/-- **Uniqueness of the logistic solution without sign conditions**: on `[0, T]`, any
function continuous on `[0, T]`, with right derivative `Λ x (1 - x / κ)` on `[0, T)` and
`x 0 = C₀`, equals the explicit solution, provided `κ ≠ 0` and the logistic denominator
is nonzero on `[0, T]`. This covers the `Λ < 0` case, which
`eqOn_logistic_of_hasDerivWithinAt` (requiring `0 ≤ Λ` and `0 < κ`) does not; the proof
follows the same Picard–Lindelöf argument, with `|κ|` in the Lipschitz constant. -/
private theorem eqOn_logistic_of_neg {Λ κ C₀ T : ℝ} (hκ : κ ≠ 0)
    (hden : ∀ t ∈ Set.Icc (0 : ℝ) T, κ + C₀ * (Real.exp (Λ * t) - 1) ≠ 0)
    {x : ℝ → ℝ} (hc : ContinuousOn x (Set.Icc 0 T))
    (hd : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt x (Λ * x t * (1 - x t / κ)) (Set.Ici t) t)
    (h0 : x 0 = C₀) : Set.EqOn x (logistic Λ κ C₀) (Set.Icc 0 T) := by
  set g := logistic Λ κ C₀ with hg
  have hgd : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt g (Λ * g t * (1 - g t / κ)) t :=
    fun t ht => MathlibExt.Biology.Dynamics.Logistic.hasDerivAt_logistic hκ (hden t ht)
  have hgc : ContinuousOn g (Set.Icc 0 T) :=
    fun t ht => (hgd t ht).continuousAt.continuousWithinAt
  obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  set M := max Cx Cg
  have habs : (0 : ℝ) < |κ| := abs_pos.mpr hκ
  have hLip : ∀ t ∈ Set.Ico (0 : ℝ) T,
      LipschitzOnWith (Real.toNNReal (|Λ| * (1 + 2 * M / |κ|)))
        (fun y : ℝ => Λ * y * (1 - y / κ)) (Metric.closedBall 0 M) := by
    intro _ _
    apply LipschitzOnWith.of_dist_le'
    intro y hy z hz
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hy hz
    rw [Real.dist_eq, Real.dist_eq]
    have hfac : Λ * y * (1 - y / κ) - Λ * z * (1 - z / κ)
        = Λ * (y - z) * (1 - (y + z) / κ) := by ring
    rw [hfac, abs_mul, abs_mul]
    have h1 : |1 - (y + z) / κ| ≤ 1 + 2 * M / |κ| := by
      calc |1 - (y + z) / κ| ≤ |1| + |(y + z) / κ| := abs_sub _ _
        _ = 1 + |y + z| / |κ| := by rw [abs_one, abs_div]
        _ ≤ 1 + 2 * M / |κ| := by
          gcongr
          calc |y + z| ≤ |y| + |z| := abs_add_le _ _
            _ ≤ M + M := add_le_add hy hz
            _ = 2 * M := by ring
    calc |Λ| * |y - z| * |1 - (y + z) / κ|
        ≤ |Λ| * |y - z| * (1 + 2 * M / |κ|) := by gcongr
      _ = |Λ| * (1 + 2 * M / |κ|) * |y - z| := by ring
  have hmem : ∀ (f : ℝ → ℝ) (C : ℝ), (∀ t ∈ Set.Icc (0 : ℝ) T, ‖f t‖ ≤ C) → C ≤ M →
      ∀ t ∈ Set.Ico (0 : ℝ) T, f t ∈ Metric.closedBall (0 : ℝ) M := by
    intro f C hC hCM t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hC t (Set.Ico_subset_Icc_self ht)).trans hCM
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ y => Λ * y * (1 - y / κ))
    (s := fun _ => Metric.closedBall 0 M) hLip hc hd
    (hmem x Cx hCx (le_max_left _ _)) hgc
    (fun t ht => (hgd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (hmem g Cg hCg (le_max_right _ _))
    (by rw [h0, hg, MathlibExt.Biology.Dynamics.Logistic.logistic_zero _ hκ])

/-- Three distinct reals can be ordered increasingly. -/
private theorem sort_three {t₁ t₂ t₃ : ℝ} (h₁₂ : t₁ ≠ t₂) (h₁₃ : t₁ ≠ t₃)
    (h₂₃ : t₂ ≠ t₃) :
    ∃ s₁ s₂ s₃ : ℝ, s₁ < s₂ ∧ s₂ < s₃ ∧ ({s₁, s₂, s₃} : Set ℝ) = {t₁, t₂, t₃} := by
  rcases lt_trichotomy t₁ t₂ with h12 | rfl | h21
  · rcases lt_trichotomy t₂ t₃ with h23 | rfl | h32
    · exact ⟨t₁, t₂, t₃, h12, h23, rfl⟩
    · exact absurd rfl h₂₃
    · rcases lt_trichotomy t₁ t₃ with h13 | rfl | h31
      · exact ⟨t₁, t₃, t₂, h13, h32, by ext x; simp; tauto⟩
      · exact absurd rfl h₁₃
      · exact ⟨t₃, t₁, t₂, h31, h12, by ext x; simp; tauto⟩
  · exact absurd rfl h₁₂
  · rcases lt_trichotomy t₁ t₃ with h13 | rfl | h31
    · exact ⟨t₂, t₁, t₃, h21, h13, by ext x; simp; tauto⟩
    · exact absurd rfl h₁₃
    · rcases lt_trichotomy t₂ t₃ with h23 | rfl | h32
      · exact ⟨t₂, t₃, t₁, h23, h31, by ext x; simp; tauto⟩
      · exact absurd rfl h₂₃
      · exact ⟨t₃, t₂, t₁, h32, h21, by ext x; simp; tauto⟩

/-- A function `p + q * exp (γ * t)` with `γ ≠ 0` vanishing at two distinct points is
identically zero: Rolle's theorem gives a zero of the derivative, forcing `q = 0`. -/
private theorem exp_add_const_eq_zero_of_two {p q γ s s' : ℝ} (hlt : s < s')
    (hγ : γ ≠ 0) (h0 : p + q * Real.exp (γ * s) = 0)
    (h1 : p + q * Real.exp (γ * s') = 0) : p = 0 ∧ q = 0 := by
  have hφ : ∀ x : ℝ, HasDerivAt (fun t => p + q * Real.exp (γ * t))
      (q * (Real.exp (γ * x) * γ)) x := by
    intro x
    have he : HasDerivAt (fun t => Real.exp (γ * t)) (Real.exp (γ * x) * γ) x := by
      simpa using ((hasDerivAt_id x).const_mul γ).exp
    exact (he.const_mul q).const_add p
  have hcont : ContinuousOn (fun t => p + q * Real.exp (γ * t)) (Set.Icc s s') :=
    fun x _ => (hφ x).continuousAt.continuousWithinAt
  have hder : ∀ x ∈ Set.Ioo s s', HasDerivAt (fun t => p + q * Real.exp (γ * t))
      (q * (Real.exp (γ * x) * γ)) x :=
    fun x _ => hφ x
  have heq : (fun t => p + q * Real.exp (γ * t)) s
      = (fun t => p + q * Real.exp (γ * t)) s' :=
    h0.trans h1.symm
  obtain ⟨u, _, hu⟩ := exists_hasDerivAt_eq_zero hlt hcont heq hder
  have hu' : q * (Real.exp (γ * u) * γ) = 0 := hu
  have hexp : Real.exp (γ * u) ≠ 0 := (Real.exp_pos _).ne'
  have hq0 : q = 0 := by
    rcases mul_eq_zero.mp hu' with h | h
    · exact h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hexp
      · exact absurd h hγ
  refine ⟨?_, hq0⟩
  rw [hq0] at h0
  simpa using h0

/-- A function `a + b * exp (α * t) + c * exp (β * t)` with nonzero distinct `α`, `β`
vanishing at three strictly increasing points has all coefficients zero: two applications
of Rolle's theorem give two zeros of the derivative, dividing by `exp (β * t)` reduces
to the one-exponential case. -/
private theorem exp_two_add_const_eq_zero_of_three {a b c α β s₁ s₂ s₃ : ℝ}
    (h12 : s₁ < s₂) (h23 : s₂ < s₃)
    (hs1 : a + b * Real.exp (α * s₁) + c * Real.exp (β * s₁) = 0)
    (hs2 : a + b * Real.exp (α * s₂) + c * Real.exp (β * s₂) = 0)
    (hs3 : a + b * Real.exp (α * s₃) + c * Real.exp (β * s₃) = 0)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hh : ∀ x : ℝ, HasDerivAt
      (fun t => a + b * Real.exp (α * t) + c * Real.exp (β * t))
      (b * (Real.exp (α * x) * α) + c * (Real.exp (β * x) * β)) x := by
    intro x
    have hea : HasDerivAt (fun t => Real.exp (α * t)) (Real.exp (α * x) * α) x := by
      simpa using ((hasDerivAt_id x).const_mul α).exp
    have heb : HasDerivAt (fun t => Real.exp (β * t)) (Real.exp (β * x) * β) x := by
      simpa using ((hasDerivAt_id x).const_mul β).exp
    exact ((hea.const_mul b).const_add a).add (heb.const_mul c)
  have hcont : ∀ s s' : ℝ, ContinuousOn
      (fun t => a + b * Real.exp (α * t) + c * Real.exp (β * t)) (Set.Icc s s') :=
    fun s s' x _ => (hh x).continuousAt.continuousWithinAt
  have hder : ∀ s s' x : ℝ, x ∈ Set.Ioo s s' → HasDerivAt
      (fun t => a + b * Real.exp (α * t) + c * Real.exp (β * t))
      (b * (Real.exp (α * x) * α) + c * (Real.exp (β * x) * β)) x :=
    fun s s' x _ => hh x
  obtain ⟨u₁, hu₁mem, hu₁⟩ :=
    exists_hasDerivAt_eq_zero h12 (hcont s₁ s₂) (hs1.trans hs2.symm) (hder s₁ s₂)
  obtain ⟨u₂, hu₂mem, hu₂⟩ :=
    exists_hasDerivAt_eq_zero h23 (hcont s₂ s₃) (hs2.trans hs3.symm) (hder s₂ s₃)
  have hult : u₁ < u₂ := lt_trans hu₁mem.2 hu₂mem.1
  have hu₁' : b * (Real.exp (α * u₁) * α) + c * (Real.exp (β * u₁) * β) = 0 := hu₁
  have hu₂' : b * (Real.exp (α * u₂) * α) + c * (Real.exp (β * u₂) * β) = 0 := hu₂
  have key : ∀ u : ℝ, Real.exp (β * u) * (b * α * Real.exp ((α - β) * u) + c * β)
      = b * (Real.exp (α * u) * α) + c * (Real.exp (β * u) * β) := by
    intro u
    have hexp : Real.exp (β * u) * Real.exp ((α - β) * u) = Real.exp (α * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linear_combination (b * α) * hexp
  have hψ : ∀ u : ℝ, b * (Real.exp (α * u) * α) + c * (Real.exp (β * u) * β) = 0 →
      c * β + b * α * Real.exp ((α - β) * u) = 0 := by
    intro u hu
    have h := key u
    rw [hu] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (Real.exp_pos _).ne'
    · rwa [add_comm] at h
  have hsub : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  obtain ⟨hcb, hba⟩ := exp_add_const_eq_zero_of_two hult hsub (hψ u₁ hu₁') (hψ u₂ hu₂')
  have hb0 : b = 0 := by
    rcases mul_eq_zero.mp hba with h | h
    · exact h
    · exact absurd h hα
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp hcb with h | h
    · exact h
    · exact absurd h hβ
  have ha0 : a = 0 := by
    rw [hb0, hc0] at hs1
    simpa using hs1
  exact ⟨ha0, hb0, hc0⟩

/-- When `κ = C₀` the logistic solution is the constant `C₀`. -/
private theorem logistic_const_of_kappa {Λ κ C₀ : ℝ} (hC₀ : 0 < C₀) (hκC : κ = C₀)
    (t : ℝ) : logistic Λ κ C₀ t = C₀ := by
  have hC₀ne : C₀ ≠ 0 := hC₀.ne'
  have he : Real.exp (Λ * t) ≠ 0 := (Real.exp_pos _).ne'
  have hD : C₀ + C₀ * (Real.exp (Λ * t) - 1) = C₀ * Real.exp (Λ * t) := by ring
  have hCe : C₀ * Real.exp (Λ * t) ≠ 0 := mul_ne_zero hC₀ne he
  unfold logistic
  rw [hκC, hD]
  field_simp

/-- At one observation time, agreement of two closed-form trajectories cross-multiplies
(the primed denominator is nonzero, else the true trajectory would vanish) to a vanishing
two-exponential sum. -/
private theorem cross_mul_eq_zero {Λ Λ' κ κ' C₀ t : ℝ} (hC₀ : 0 < C₀)
    (hκne : κ ≠ 0) (hD : C₀ + (κ - C₀) * Real.exp (-(Λ * t)) ≠ 0)
    (he : κ' * C₀ / (C₀ + (κ' - C₀) * Real.exp (-(Λ' * t)))
      = κ * C₀ / (C₀ + (κ - C₀) * Real.exp (-(Λ * t)))) :
    C₀ * (κ - κ') + κ * (κ' - C₀) * Real.exp ((-Λ') * t)
      + (-(κ' * (κ - C₀))) * Real.exp ((-Λ) * t) = 0 := by
  have hD' : C₀ + (κ' - C₀) * Real.exp (-(Λ' * t)) ≠ 0 := by
    intro hcon
    rw [hcon, div_zero] at he
    have hnum : κ * C₀ ≠ 0 := mul_ne_zero hκne hC₀.ne'
    have h0 : κ * C₀ / (C₀ + (κ - C₀) * Real.exp (-(Λ * t))) = 0 := he.symm
    rcases div_eq_zero_iff.mp h0 with h | h
    · exact hnum h
    · exact hD h
  have hmul := (div_eq_div_iff hD' hD).mp he
  have hmul' : κ' * (C₀ + (κ - C₀) * Real.exp (-(Λ * t)))
      = κ * (C₀ + (κ' - C₀) * Real.exp (-(Λ' * t))) := by
    apply mul_right_cancel₀ hC₀.ne'
    linear_combination hmul
  have r1 : -(Λ' * t) = (-Λ') * t := by ring
  have r2 : -(Λ * t) = (-Λ) * t := by ring
  rw [r1, r2] at hmul'
  linear_combination -hmul'

/-- Curve points `(μ, μ - Λ, κμ/Λ)` with `μ > max 0 Λ` have positive parameters and the
same trajectory, since `κμ/Λ = Kμ/λ > 0` and both `(Λ, κ)`-invariants are preserved. -/
private theorem curve_mem {lam d K C₀ Λ κ μ : ℝ} (hK : 0 < K) (hlam : 0 < lam)
    (hne : lam ≠ d) (hΛ : Λ = lam - d) (hκ : κ = K * Λ / lam)
    (hμ : max 0 Λ < μ) :
    0 < μ ∧ 0 < μ - Λ ∧ 0 < κ * μ / Λ ∧
      harvestTraj μ (μ - Λ) (κ * μ / Λ) C₀ = harvestTraj lam d K C₀ := by
  have hΛne : Λ ≠ 0 := lambda_ne_zero hne hΛ
  have hlamne : lam ≠ 0 := hlam.ne'
  have hμ0 : 0 < μ := lt_of_le_of_lt (le_max_left 0 Λ) hμ
  have hμΛ : Λ < μ := lt_of_le_of_lt (le_max_right 0 Λ) hμ
  have hμne : μ ≠ 0 := hμ0.ne'
  have hpos : 0 < κ * μ / Λ := by
    have hKμ : κ * μ / Λ = K * μ / lam := by
      rw [hκ]
      field_simp
    rw [hKμ]
    exact div_pos (mul_pos hK hμ0) hlam
  have e1 : μ - (μ - Λ) = Λ := by ring
  have e2 : κ * μ / Λ * (μ - (μ - Λ)) / μ = κ := by
    field_simp
    ring
  refine ⟨hμ0, sub_pos.mpr hμΛ, hpos, ?_⟩
  unfold harvestTraj
  rw [e2, e1, ← hΛ, ← hκ]

/-- **Structural non-identifiability of logistic growth with harvesting.** Let `λ, K > 0`, `d : ℝ`
with `λ ≠ d`, `C₀ > 0`, `Λ = λ - d` and `κ = KΛ/λ`. Then the harvested vector field is the
logistic vector field of rate `Λ` and capacity `κ`; the trajectory is
`C(t) = κC₀/(C₀ + (κ - C₀)e^{-Λt})` and solves the harvested equation for `t ≥ 0`; every
forward solution with `C(0) = C₀` equals the trajectory; it depends on `(λ, d, K)` only
through `(Λ, κ)`, hence is constant on each curve `{(μ, μ - Λ, κμ/Λ) : μ > max 0 Λ}`
(whose points have positive parameters), so `λ, d, K` are not structurally identifiable
from noise-free observations of `C` on any time set; `(Λ, κ)` is identifiable from
observations at three distinct times `t ≥ 0` when `C` is not constant; and `C(t) → κ` if
`λ > d` while `C(t) → 0` if `λ < d` (correcting the source's printed `C(t) → K`: its
solution (5) tends to `κ = K(λ - d)/λ`, which is strictly less than `K` when `0 < d < λ`).

Observation times are stated for `t ≥ 0`, the forward-time domain of the initial value
problem at `t = 0`.

Source: M. J. Simpson and O. J. Maclaren, "Making predictions using poorly identified
mathematical models", Bulletin of Mathematical Biology (2024),
https://doi.org/10.1007/s11538-024-01294-0, PMCID PMC11129983, equations (3)-(5) and
Section 2.2. -/
public theorem logistic_harvesting_nonidentifiable
    (lam d K C₀ Λ κ : ℝ)
    (hlam : 0 < lam) (hK : 0 < K) (hne : lam ≠ d) (hC₀ : 0 < C₀)
    (hΛ : Λ = lam - d) (hκ : κ = K * Λ / lam) :
    (∀ C : ℝ, lam * C * (1 - C / K) - d * C = Λ * C * (1 - C / κ))
    ∧ (∀ t : ℝ, harvestTraj lam d K C₀ t
        = κ * C₀ / (C₀ + (κ - C₀) * Real.exp (-(Λ * t))))
    ∧ (∀ t : ℝ, 0 ≤ t → HasDerivAt (harvestTraj lam d K C₀)
        (lam * harvestTraj lam d K C₀ t * (1 - harvestTraj lam d K C₀ t / K)
          - d * harvestTraj lam d K C₀ t) t)
    ∧ (∀ C : ℝ → ℝ, C 0 = C₀ →
        (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt C
          (lam * C t * (1 - C t / K) - d * C t) (Set.Ici 0) t) →
        ∀ t : ℝ, 0 ≤ t → C t = harvestTraj lam d K C₀ t)
    ∧ (∀ lam' d' K' : ℝ, lam' - d' = Λ → K' * (lam' - d') / lam' = κ →
        harvestTraj lam' d' K' C₀ = harvestTraj lam d K C₀)
    ∧ (∀ μ : ℝ, max 0 Λ < μ → 0 < μ ∧ 0 < μ - Λ ∧ 0 < κ * μ / Λ ∧
        harvestTraj μ (μ - Λ) (κ * μ / Λ) C₀ = harvestTraj lam d K C₀)
    ∧ (∃ lam' d' K' : ℝ, 0 < lam' ∧ 0 < d' ∧ 0 < K' ∧
        (lam', d', K') ≠ (lam, d, K) ∧
        harvestTraj lam' d' K' C₀ = harvestTraj lam d K C₀)
    ∧ (∀ Λ' κ' t₁ t₂ t₃ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → 0 ≤ t₃ → Λ' ≠ 0 → κ' ≠ 0 →
        t₁ ≠ t₂ → t₁ ≠ t₃ → t₂ ≠ t₃ →
        logistic Λ' κ' C₀ t₁ = logistic Λ κ C₀ t₁ →
        logistic Λ' κ' C₀ t₂ = logistic Λ κ C₀ t₂ →
        logistic Λ' κ' C₀ t₃ = logistic Λ κ C₀ t₃ →
        (∃ t t' : ℝ, logistic Λ κ C₀ t ≠ logistic Λ κ C₀ t') →
        Λ' = Λ ∧ κ' = κ)
    ∧ (lam > d → Tendsto (harvestTraj lam d K C₀) atTop (𝓝 κ))
    ∧ (lam < d → Tendsto (harvestTraj lam d K C₀) atTop (𝓝 0))
    := by
  have hΛne : Λ ≠ 0 := lambda_ne_zero hne hΛ
  have hκne : κ ≠ 0 := kappa_ne_zero hlam hK hne hΛ hκ
  have hfield : ∀ C : ℝ, lam * C * (1 - C / K) - d * C = Λ * C * (1 - C / κ) :=
    fun C => harvest_field_eq C hlam hK hne hΛ hκ
  have htraj : harvestTraj lam d K C₀ = logistic Λ κ C₀ := harvest_traj_eq hΛ hκ
  have hden : ∀ t : ℝ, 0 ≤ t → κ + C₀ * (Real.exp (Λ * t) - 1) ≠ 0 :=
    fun t ht => logistic_denom_ne hlam hK hne hC₀ hΛ hκ ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hfield
  · intro t
    rw [htraj]
    exact logistic_eq_div_form Λ κ C₀ t
  · intro t ht
    rw [htraj]
    have hder := MathlibExt.Biology.Dynamics.Logistic.hasDerivAt_logistic hκne
      (hden t ht)
    exact hder.congr_deriv (hfield _).symm
  · intro C hC0 hC t ht
    have hc : ContinuousOn C (Set.Icc 0 t) := by
      intro s hs
      exact ((hC s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
    have hd' : ∀ s ∈ Set.Ico 0 t,
        HasDerivWithinAt C (Λ * C s * (1 - C s / κ)) (Set.Ici s) s := by
      intro s hs
      have h1 := hC s hs.1
      have h2 := h1.mono (Set.Ici_subset_Ici.mpr hs.1)
      rwa [hfield] at h2
    rcases le_total 0 Λ with hΛnn | _
    · have hΛpos : 0 < Λ := lt_of_le_of_ne hΛnn hΛne.symm
      have hκpos : 0 < κ := kappa_pos_of_pos hlam hK hΛpos hκ
      have hEq := MathlibExt.Biology.Dynamics.Logistic.eqOn_logistic_of_hasDerivWithinAt
        hκpos hC₀ hΛnn hc hd' hC0
      have hmem : t ∈ Set.Icc 0 t := Set.right_mem_Icc.mpr ht
      have hcon := hEq hmem
      rw [htraj]
      exact hcon
    · have hEq := eqOn_logistic_of_neg hκne (fun s hs => hden s hs.1) hc hd' hC0
      have hmem : t ∈ Set.Icc 0 t := Set.right_mem_Icc.mpr ht
      have hcon := hEq hmem
      rw [htraj]
      exact hcon
  · intro lam' d' K' h1 h2
    unfold harvestTraj
    rw [h2, h1, ← hΛ, ← hκ]
  · intro μ hμ
    exact curve_mem hK hlam hne hΛ hκ hμ
  · have hμmax : max 0 Λ < max (max 0 Λ) lam + 1 := by
      have hle : max 0 Λ ≤ max (max 0 Λ) lam := le_max_left _ _
      linarith
    have hμlam : max (max 0 Λ) lam + 1 ≠ lam := by
      have hle : lam ≤ max (max 0 Λ) lam := le_max_right _ _
      linarith
    obtain ⟨h1, h2, h3, h4⟩ := curve_mem hK hlam hne hΛ hκ hμmax
    refine ⟨max (max 0 Λ) lam + 1, max (max 0 Λ) lam + 1 - Λ,
      κ * (max (max 0 Λ) lam + 1) / Λ, h1, h2, h3, ?_, h4⟩
    intro hcon
    have hfst : max (max 0 Λ) lam + 1 = lam := congrArg Prod.fst hcon
    exact hμlam hfst
  · intro Λ' κ' t₁ t₂ t₃ ht₁ ht₂ ht₃ hΛ' hκ' h12 h13 h23 e1 e2 e3 hnc
    have f1 := logistic_eq_div_form Λ κ C₀ t₁
    have f1' := logistic_eq_div_form Λ' κ' C₀ t₁
    have f2 := logistic_eq_div_form Λ κ C₀ t₂
    have f2' := logistic_eq_div_form Λ' κ' C₀ t₂
    have f3 := logistic_eq_div_form Λ κ C₀ t₃
    have f3' := logistic_eq_div_form Λ' κ' C₀ t₃
    rw [f1', f1] at e1
    rw [f2', f2] at e2
    rw [f3', f3] at e3
    have hD1 : C₀ + (κ - C₀) * Real.exp (-(Λ * t₁)) ≠ 0 :=
      logistic_denom_two_ne (hden t₁ ht₁)
    have hD2 : C₀ + (κ - C₀) * Real.exp (-(Λ * t₂)) ≠ 0 :=
      logistic_denom_two_ne (hden t₂ ht₂)
    have hD3 : C₀ + (κ - C₀) * Real.exp (-(Λ * t₃)) ≠ 0 :=
      logistic_denom_two_ne (hden t₃ ht₃)
    have key1 := cross_mul_eq_zero hC₀ hκne hD1 e1
    have key2 := cross_mul_eq_zero hC₀ hκne hD2 e2
    have key3 := cross_mul_eq_zero hC₀ hκne hD3 e3
    obtain ⟨s₁, s₂, s₃, hlt12, hlt23, hset⟩ := sort_three h12 h13 h23
    have Pall : ∀ s ∈ ({s₁, s₂, s₃} : Set ℝ),
        C₀ * (κ - κ') + κ * (κ' - C₀) * Real.exp ((-Λ') * s)
          + (-(κ' * (κ - C₀))) * Real.exp ((-Λ) * s) = 0 := by
      intro s hs
      rw [hset] at hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl
      · exact key1
      · exact key2
      · exact key3
    have ks1 := Pall s₁ (by simp)
    have ks2 := Pall s₂ (by simp)
    have ks3 := Pall s₃ (by simp)
    rcases eq_or_ne Λ' Λ with hEq | hNe
    · rw [hEq] at ks1 ks2
      have key1' : C₀ * (κ - κ')
          + (κ * (κ' - C₀) + (-(κ' * (κ - C₀)))) * Real.exp ((-Λ) * s₁) = 0 := by
        linear_combination ks1
      have key2' : C₀ * (κ - κ')
          + (κ * (κ' - C₀) + (-(κ' * (κ - C₀)))) * Real.exp ((-Λ) * s₂) = 0 := by
        linear_combination ks2
      obtain ⟨hA, -⟩ :=
        exp_add_const_eq_zero_of_two hlt12 (neg_ne_zero.mpr hΛne) key1' key2'
      have hκκ' : κ = κ' := by
        have hsub : κ - κ' = 0 := by
          rcases mul_eq_zero.mp hA with h | h
          · exact absurd h hC₀.ne'
          · exact h
        exact sub_eq_zero.mp hsub
      exact ⟨hEq, hκκ'.symm⟩
    · have hαβ : -Λ' ≠ -Λ := by
        intro hcon
        apply hNe
        have h2 := congrArg Neg.neg hcon
        simpa using h2
      obtain ⟨-, -, hC⟩ := exp_two_add_const_eq_zero_of_three hlt12 hlt23 ks1 ks2 ks3
        (neg_ne_zero.mpr hΛ') (neg_ne_zero.mpr hΛne) hαβ
      have hκC₀ : κ = C₀ := by
        have h1 : κ' * (κ - C₀) = 0 := neg_eq_zero.mp hC
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h hκ'
        · exact sub_eq_zero.mp h
      exfalso
      obtain ⟨t, t', htt'⟩ := hnc
      apply htt'
      have hc1 : logistic Λ κ C₀ t = C₀ := logistic_const_of_kappa hC₀ hκC₀ t
      have hc2 : logistic Λ κ C₀ t' = C₀ := logistic_const_of_kappa hC₀ hκC₀ t'
      rw [hc1, hc2]
  · intro hlamd
    have hΛpos : 0 < Λ := by
      rw [hΛ]
      exact sub_pos.mpr hlamd
    rw [htraj]
    exact MathlibExt.Biology.Dynamics.Logistic.tendsto_logistic_atTop hΛpos hC₀
  · intro hlamd
    have hΛneg : Λ < 0 := by
      rw [hΛ]
      exact sub_neg.mpr hlamd
    have hμ : Tendsto (fun t => (-Λ) * t) atTop atTop :=
      tendsto_id.const_mul_atTop (by linarith : (0 : ℝ) < -Λ)
    have he : Tendsto (fun t => Real.exp (Λ * t)) atTop (𝓝 0) := by
      have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hμ
      have hfun : (fun x => Real.exp (-x)) ∘ (fun t => (-Λ) * t)
          = fun t => Real.exp (Λ * t) := by
        funext t
        simp only [Function.comp_apply]
        congr 1
        ring
      rw [hfun] at hcomp
      exact hcomp
    have hnum : Tendsto (fun t => κ * C₀ * Real.exp (Λ * t)) atTop (𝓝 (κ * C₀ * 0)) :=
      tendsto_const_nhds.mul he
    have hdenlim : Tendsto (fun t => κ + C₀ * (Real.exp (Λ * t) - 1)) atTop
        (𝓝 (κ + C₀ * (0 - 1))) :=
      tendsto_const_nhds.add ((he.sub_const 1).const_mul C₀)
    have hne' : κ + C₀ * (0 - 1) ≠ 0 := by
      have hκneg : κ < 0 := kappa_neg_of_neg hlam hK hΛneg hκ
      have hlt : κ + C₀ * (0 - 1) < 0 := by linarith
      exact hlt.ne
    have hlim := hnum.div hdenlim hne'
    have hfun : (fun t => κ * C₀ * Real.exp (Λ * t))
          / (fun t => κ + C₀ * (Real.exp (Λ * t) - 1)) = logistic Λ κ C₀ := by
      funext t
      simp [logistic, Pi.div_apply]
    have hval : κ * C₀ * 0 / (κ + C₀ * (0 - 1)) = 0 := by simp
    rw [htraj]
    rw [hfun, hval] at hlim
    exact hlim

end WantedExt.Biology.LogisticHarvestingNonidentifiabilityWanted
