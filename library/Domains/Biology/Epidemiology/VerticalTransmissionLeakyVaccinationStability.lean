/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination
import Domains.Biology.Epidemiology.SEIRGlobalStability
import MathlibExt.Analysis.ODE.LaSalle
import MathlibExt.Analysis.ODE.LyapunovStability
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global stability in the mumps model with vertical transmission and leaky vaccination

This module proves Theorems 2 and 3 of Li, Liu and Wang (2018) for the reduced SVEIL mumps model
defined in `Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination`. Both results assume
`p.IsAdmissible`:

* `dfe_globallyStable`: for `R₀ ≤ 1`, the disease-free equilibrium `dfe p` is Lyapunov stable
  and globally attractive on `feasible`.
* `endemic_globallyStable`: for `ρ = ε₁ = 0`, `0 < ε`, `0 < γ < 1`, and `1 < R₀`, any endemic
  equilibrium `xstar ∈ feasible` with `E[xstar] > 0` is Lyapunov stable and globally attractive
  on `{x ∈ feasible | E[x] + I[x] + L[x] > 0}`.

## References

* Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
  mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 3, Theorems 2–3
  and Appendix B.
-/

@[expose] public section

open Filter Topology Set Real
open Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination
open MathlibExt.Analysis.ODE

namespace WantedExt.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationWanted

local notation "E[" x "]" => x (Sum.inl (Sum.inl 0))
local notation "I[" x "]" => x (Sum.inl (Sum.inr 0))
local notation "L[" x "]" => x (Sum.inl (Sum.inr 1))
local notation "S[" x "]" => x (Sum.inr 0)
local notation "V[" x "]" => x (Sum.inr 1)

section Helpers

private theorem denom_pos {p : Params} (hp : p.IsAdmissible) :
    0 < p.ε + p.ω + p.μ := by
  have := hp.ε_nonneg; have := hp.ω_nonneg; have := hp.μ_pos; positivity

private theorem S0_add_V0 {p : Params} (hp : p.IsAdmissible) : S0 p + V0 p = 1 := by
  have hd := (denom_pos hp).ne'
  rw [S0, V0, ← add_div, div_eq_one_iff_eq hd]
  ring

private theorem S0_pos {p : Params} (hp : p.IsAdmissible) : 0 < S0 p := by
  exact div_pos (by have := hp.ω_nonneg; have := hp.μ_pos; positivity) (denom_pos hp)

private theorem S_add_V_le_one {x : State} (hx : x ∈ feasible) : S[x] + V[x] ≤ 1 := by
  have hx0 := hx.1
  have hx1 := hx.2
  have hsum : ∑ i, x i = E[x] + I[x] + L[x] + S[x] + V[x] := by
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]; ring
  have hE := hx0 (Sum.inl (Sum.inl 0))
  have hI := hx0 (Sum.inl (Sum.inr 0))
  have hL := hx0 (Sum.inl (Sum.inr 1))
  linarith

private theorem coord_le_one {x : State} (hx : x ∈ feasible)
    (i : (Fin 1 ⊕ Fin 2) ⊕ Fin 2) : x i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2

private theorem feasible_isClosed : IsClosed (feasible : Set State) := by
  have h1 : IsClosed {x : State | ∀ i, 0 ≤ x i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {x : State | ∑ i, x i ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2

private theorem feasible_isCompact : IsCompact (feasible : Set State) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1))
    feasible_isClosed ?_
  intro x hx i _
  exact ⟨hx.1 i, coord_le_one hx i⟩

private theorem field_lipschitzOn_feasible (p : Params) :
    ∃ L : NNReal, LipschitzOnWith L (field p) feasible :=
  LocallyLipschitzOn.exists_lipschitzOnWith_of_compact feasible_isCompact
    (contDiff_field p).locallyLipschitz.locallyLipschitzOn

private theorem isSolution_to_integralCurveOn {p : Params} {x : ℝ → State}
    (hx : IsSolution p x) : IsIntegralCurveOn x (fun _ => field p) (Ici 0) :=
  fun t ht => (hx t ht).hasDerivWithinAt

private theorem isForwardInvariant_feasible {p : Params} (hp : p.IsAdmissible) :
    IsForwardInvariant (field p) feasible := by
  intro x₀ hx₀
  obtain ⟨x, hx0, hx⟩ := exists_isSolution hp hx₀
  exact ⟨x, isSolution_to_integralCurveOn hx, hx0,
    fun t ht => hx.mem_feasible hp (hx0.symm ▸ hx₀) ht⟩

/-- If `u' ≤ -k * u` on `Ici a`, then `u t ≤ u a * exp (-k * (t - a))` for `a ≤ t`. -/
private theorem le_exp_neg_mul_of_le {u u' : ℝ → ℝ} {a k : ℝ}
    (hd : ∀ t, a ≤ t → HasDerivAt u (u' t) t)
    (hle : ∀ t, a ≤ t → u' t ≤ -k * u t)
    {t : ℝ} (ht : a ≤ t) : u t ≤ u a * exp (-k * (t - a)) := by
  let v : ℝ → ℝ := fun s => u (a + s)
  let v' : ℝ → ℝ := fun s => u' (a + s)
  have hv : ∀ s, 0 ≤ s → HasDerivWithinAt v (v' s) (Ici 0) s := fun s hs => by
    have hcomp := (hd (a + s) (by linarith)).comp s ((hasDerivAt_id' s).const_add a)
    simp only [mul_one] at hcomp
    exact hcomp.hasDerivWithinAt
  have hv_le : ∀ s, 0 ≤ s → v' s ≤ -k * v s := fun s hs => hle (a + s) (by linarith)
  have hres := le_exp_mul_of_hasDerivWithinAt_Ici (a := k) hv hv_le (sub_nonneg.2 ht)
  simpa [v, add_sub_cancel, mul_comm] using hres

/-- If `u' ≥ -k * u` on `Ici a` and `u a > 0`, then `u t > 0` for all `a ≤ t`. -/
private theorem pos_of_ge_neg_mul {u u' : ℝ → ℝ} {a k : ℝ} (ha : 0 < u a)
    (hd : ∀ t, a ≤ t → HasDerivAt u (u' t) t)
    (hge : ∀ t, a ≤ t → -k * u t ≤ u' t)
    {t : ℝ} (ht : a ≤ t) : 0 < u t := by
  have hle := le_exp_neg_mul_of_le (u := fun s => -u s) (u' := fun s => -u' s) (k := k)
    (fun s hs => (hd s hs).neg) (fun s hs => by linarith [hge s hs]) ht
  have hexp : 0 < u a * exp (-k * (t - a)) := mul_pos ha (exp_pos _)
  linarith

/-- If `u' ≥ c - k * u` on `Icc a t` with `c > 0` and `u a ≥ 0`, then `u t > 0` for `a < t`. -/
private theorem pos_of_ge_const_sub {u u' : ℝ → ℝ} {a c k : ℝ} (hc : 0 < c) (ha : 0 ≤ u a)
    {t : ℝ} (ht : a < t) (hd : ∀ s ∈ Icc a t, HasDerivAt u (u' s) s)
    (hge : ∀ s ∈ Icc a t, c - k * u s ≤ u' s) : 0 < u t := by
  let m : ℝ := c * min (exp (k * a)) (exp (k * t))
  have hm : 0 < m := mul_pos hc (lt_min (exp_pos _) (exp_pos _))
  let g : ℝ → ℝ := fun s => exp (k * s) * u s - m * s
  let g' : ℝ → ℝ := fun s => (k * exp (k * s)) * u s + exp (k * s) * u' s - m
  have hg : ∀ s ∈ Icc a t, HasDerivAt g (g' s) s := fun s hs => by
    have he : HasDerivAt (fun r => exp (k * r)) (k * exp (k * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id' s).const_mul k).exp
    exact (he.mul (hd s hs)).sub (((hasDerivAt_id' s).const_mul m).congr_deriv (mul_one m))
  have hmono : MonotoneOn g (Icc a t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t)
      (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hg s (interior_subset hs)).hasDerivWithinAt) (fun s hs => ?_)
    have hmem := interior_subset hs
    have hexp_ge : min (exp (k * a)) (exp (k * t)) ≤ exp (k * s) := by
      rcases le_or_gt 0 k with hk | hk
      · exact (min_le_left _ _).trans (exp_le_exp.2 (mul_le_mul_of_nonneg_left hmem.1 hk))
      · exact (min_le_right _ _).trans (exp_le_exp.2 (mul_le_mul_of_nonpos_left hmem.2 hk.le))
    have hcm : m ≤ c * exp (k * s) := mul_le_mul_of_nonneg_left hexp_ge hc.le
    have hge_s := hge s hmem
    dsimp only [g']
    nlinarith [exp_pos (k * s)]
  have hga : g a ≤ g t := hmono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.le
  have hgt : 0 < exp (k * t) * u t := by
    have : 0 ≤ exp (k * a) * u a := mul_nonneg (exp_pos _).le ha
    simp only [g] at hga
    nlinarith
  exact pos_of_mul_pos_right hgt (exp_pos _).le

/-- If `|u' + k * u| ≤ M` on `Ici 0` with `k > 0` and `M ≥ 0`, then `|u t| ≤ |u 0| + M / k` for
all `t ≥ 0`. -/
private theorem abs_le_of_abs_deriv_add_le {u u' : ℝ → ℝ} {k M : ℝ} (hk : 0 < k) (hM : 0 ≤ M)
    (hd : ∀ t, 0 ≤ t → HasDerivAt u (u' t) t)
    (habs : ∀ t, 0 ≤ t → |u' t + k * u t| ≤ M)
    {t : ℝ} (ht : 0 ≤ t) : |u t| ≤ |u 0| + M / k := by
  have hup := le_exp_neg_mul_of_le (u := fun s => u s - M / k) (u' := u') (a := 0) (k := k)
    (fun s hs => (hd s hs).sub_const (M / k)) (fun s hs => by
      have h1 := (abs_le.1 (habs s hs)).2
      have hMk : k * (M / k) = M := mul_div_cancel₀ M hk.ne'
      linarith) ht
  have hlo := le_exp_neg_mul_of_le (u := fun s => -u s - M / k) (u' := fun s => -u' s)
    (a := 0) (k := k) (fun s hs => (hd s hs).neg.sub_const (M / k)) (fun s hs => by
      have h1 := (abs_le.1 (habs s hs)).1
      have hMk : k * (M / k) = M := mul_div_cancel₀ M hk.ne'
      linarith) ht
  have hexp_pos : 0 < exp (-k * (t - 0)) := exp_pos _
  have hexp_le : exp (-k * (t - 0)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have hu0_pos : u 0 - M / k ≤ |u 0| := by linarith [le_abs_self (u 0), div_nonneg hM hk.le]
  have hu0_neg : -u 0 - M / k ≤ |u 0| := by linarith [neg_le_abs (u 0), div_nonneg hM hk.le]
  have h1 : u t - M / k ≤ |u 0| * 1 :=
    hup.trans (mul_le_mul hu0_pos hexp_le hexp_pos.le (abs_nonneg _))
  have h2 : -u t - M / k ≤ |u 0| * 1 :=
    hlo.trans (mul_le_mul hu0_neg hexp_le hexp_pos.le (abs_nonneg _))
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Helpers

section DFE

private noncomputable def dfeCI (p : Params) : ℝ :=
  p.β * susceptiblePool p / (p.δ₁ + p.μ)

private noncomputable def dfeCL (p : Params) : ℝ :=
  p.β * susceptiblePool p / (p.δ₂ + p.μ)

private noncomputable def dfeCS (p : Params) : ℝ :=
  p.β * (1 - p.κ) / (p.ε + p.ω + p.μ)

private noncomputable def dfeLyapunov (p : Params) (x : State) : ℝ :=
  E[x] + dfeCI p * I[x] + dfeCL p * L[x] + dfeCS p * max (S[x] - S0 p) 0

private theorem dfeCI_nonneg {p : Params} (hp : p.IsAdmissible) : 0 ≤ dfeCI p := by
  have := hp.β_nonneg; have := hp.κ_nonneg; have := hp.δ₁_nonneg; have := hp.μ_pos
  have hpool : 0 ≤ susceptiblePool p := by
    rw [susceptiblePool_eq]
    exact div_nonneg (by have := hp.ω_nonneg; have := hp.ε_nonneg; positivity) (denom_pos hp).le
  exact div_nonneg (mul_nonneg hp.β_nonneg hpool) (by positivity)

private theorem dfeCL_nonneg {p : Params} (hp : p.IsAdmissible) : 0 ≤ dfeCL p := by
  have := hp.β_nonneg; have := hp.κ_nonneg; have := hp.δ₂_nonneg; have := hp.μ_pos
  have hpool : 0 ≤ susceptiblePool p := by
    rw [susceptiblePool_eq]
    exact div_nonneg (by have := hp.ω_nonneg; have := hp.ε_nonneg; positivity) (denom_pos hp).le
  exact div_nonneg (mul_nonneg hp.β_nonneg hpool) (by positivity)

private theorem dfeCS_nonneg {p : Params} (hp : p.IsAdmissible) : 0 ≤ dfeCS p := by
  have := hp.β_nonneg; have := sub_nonneg.2 hp.κ_le_one; have := (denom_pos hp)
  exact div_nonneg (mul_nonneg hp.β_nonneg (sub_nonneg.2 hp.κ_le_one)) (denom_pos hp).le

private theorem field_S_le_of_mem_feasible {p : Params} (hp : p.IsAdmissible)
    {x : State} (hx : x ∈ feasible) :
    field p x (Sum.inr 0) ≤ -(p.ε + p.ω + p.μ) * (S[x] - S0 p) := by
  have hSV := S_add_V_le_one hx
  have hE := hx.1 (Sum.inl (Sum.inl 0))
  have hI := hx.1 (Sum.inl (Sum.inr 0))
  have hL := hx.1 (Sum.inl (Sum.inr 1))
  have hS := hx.1 (Sum.inr 0)
  have hρμE : 0 ≤ p.ρ * p.μ * E[x] := mul_nonneg (mul_nonneg hp.ρ_nonneg hp.μ_pos.le) hE
  have hβSIL : 0 ≤ p.β * S[x] * (I[x] + L[x]) :=
    mul_nonneg (mul_nonneg hp.β_nonneg hS) (add_nonneg hI hL)
  have hS0 : (p.ε + p.ω + p.μ) * S0 p = p.ω + p.μ := by
    rw [S0, mul_div_cancel₀ _ (denom_pos hp).ne']
  have hωV : p.ω * V[x] ≤ p.ω * (1 - S[x]) :=
    mul_le_mul_of_nonneg_left (by linarith) hp.ω_nonneg
  change p.μ - p.ρ * p.μ * E[x] - p.β * S[x] * (I[x] + L[x]) +
    p.ω * V[x] - (p.ε + p.μ) * S[x] ≤ -(p.ε + p.ω + p.μ) * (S[x] - S0 p)
  linarith

private theorem pool_sub_le_of_mem_feasible {p : Params} (hp : p.IsAdmissible)
    {x : State} (hx : x ∈ feasible) :
    S[x] + p.κ * V[x] - susceptiblePool p ≤ (1 - p.κ) * (S[x] - S0 p) := by
  have hSV := S_add_V_le_one hx
  have hpool : susceptiblePool p = (1 - p.κ) * S0 p + p.κ := by
    rw [susceptiblePool]
    have h1 := S0_add_V0 hp
    linear_combination p.κ * h1
  rw [hpool]
  nlinarith [hp.κ_nonneg]

private theorem dfe_infected_deriv_eq {p : Params} (hp : p.IsAdmissible) (x : State) :
    field p x (Sum.inl (Sum.inl 0)) + dfeCI p * field p x (Sum.inl (Sum.inr 0)) +
        dfeCL p * field p x (Sum.inl (Sum.inr 1)) =
      (p.α + p.ε₁ + p.μ) * (R0 p - 1) * E[x] +
        p.β * (S[x] + p.κ * V[x] - susceptiblePool p) * (I[x] + L[x]) := by
  have h1 : p.δ₁ + p.μ ≠ 0 := by have := hp.δ₁_nonneg; have := hp.μ_pos; positivity
  have h2 : p.δ₂ + p.μ ≠ 0 := by have := hp.δ₂_nonneg; have := hp.μ_pos; positivity
  have hk : p.α + p.ε₁ + p.μ ≠ 0 := by
    have := hp.α_pos; have := hp.ε₁_nonneg; have := hp.μ_pos; positivity
  rw [R0_eq hp]
  simp only [dfeCI, dfeCL]
  change (p.β * S[x] * (I[x] + L[x]) + p.κ * p.β * V[x] * (I[x] + L[x]) +
      p.ρ * p.μ * E[x] - (p.α + p.ε₁ + p.μ) * E[x]) +
      (p.β * susceptiblePool p / (p.δ₁ + p.μ)) * (p.α * p.γ * E[x] - (p.δ₁ + p.μ) * I[x]) +
      (p.β * susceptiblePool p / (p.δ₂ + p.μ)) * (p.α * (1 - p.γ) * E[x] - (p.δ₂ + p.μ) * L[x]) =
    _
  field_simp
  ring

private theorem S_sub_S0_le_of_isIntegralCurveOn {p : Params} (hp : p.IsAdmissible)
    {x : ℝ → State} {a : ℝ}
    (hx : ∀ t, a ≤ t → HasDerivAt x (field p (x t)) t)
    (hxK : ∀ t, a ≤ t → x t ∈ feasible) {t : ℝ} (ht : a ≤ t) :
    S[x t] - S0 p ≤ (S[x a] - S0 p) * exp (-(p.ε + p.ω + p.μ) * (t - a)) := by
  refine le_exp_neg_mul_of_le (fun s hs =>
    (hasDerivAt_pi.1 (hx s hs) (Sum.inr 0)).sub_const (S0 p))
    (fun s hs => field_S_le_of_mem_feasible hp (hxK s hs)) ht

private theorem S_le_S0_of_entire {p : Params} (hp : p.IsAdmissible)
    {φ : ℝ → State} (hφ : IsIntegralCurve φ (fun _ => field p))
    (hφK : ∀ t, φ t ∈ feasible) (t : ℝ) : S[φ t] ≤ S0 p := by
  by_contra hgt
  push Not at hgt
  set d := S[φ t] - S0 p
  have hd : 0 < d := sub_pos.2 hgt
  have hk : 0 < p.ε + p.ω + p.μ := (denom_pos hp)
  have hbound : 0 ≤ 1 - S0 p := by
    have := S0_add_V0 hp
    have hV0 : 0 ≤ V0 p := div_nonneg hp.ε_nonneg (denom_pos hp).le
    linarith
  have hexp : Tendsto (fun s : ℝ => (1 - S0 p) * exp (-(p.ε + p.ω + p.μ) * (t - s)))
      atBot (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -(p.ε + p.ω + p.μ) * (t - s)) atBot atBot := by
      have : Tendsto (fun s : ℝ => t - s) atBot atTop := by
        simp only [sub_eq_add_neg]
        exact tendsto_const_nhds.add_atTop
          (tendsto_neg_atBot_atTop : Tendsto Neg.neg atBot (atTop : Filter ℝ))
      exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hk) this
    simpa using tendsto_const_nhds.mul (tendsto_exp_atBot.comp h1)
  obtain ⟨s, hlt, hs⟩ := ((tendsto_order.1 hexp).2 d hd).and (eventually_le_atBot t) |>.exists
  have hle := S_sub_S0_le_of_isIntegralCurveOn hp (fun r _ => hφ r) (fun r _ => hφK r) hs
  have hS1 : S[φ s] - S0 p ≤ 1 - S0 p := by linarith [coord_le_one (hφK s) (Sum.inr 0)]
  have hle2 : d ≤ (1 - S0 p) * exp (-(p.ε + p.ω + p.μ) * (t - s)) :=
    hle.trans (mul_le_mul_of_nonneg_right hS1 (exp_pos _).le)
  linarith

private theorem dfeLyapunov_continuous {p : Params} : Continuous (dfeLyapunov p) := by
  unfold dfeLyapunov
  fun_prop

private theorem dfeLyapunov_antitone {p : Params} (hp : p.IsAdmissible) (hR : R0 p ≤ 1)
    {x : ℝ → State} (hx : IsSolution p x) (hx0 : x 0 ∈ feasible) :
    AntitoneOn (fun t => dfeLyapunov p (x t)) (Ici 0) := by
  have hxK : ∀ t, 0 ≤ t → x t ∈ feasible := fun t ht => hx.mem_feasible hp hx0 ht
  have hxc : ContinuousOn x (Ici 0) := fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have hsub1 : ∀ c d, 0 ≤ c → c ≤ d → (∀ t ∈ Ico c d, S0 p < S[x t]) →
      dfeLyapunov p (x d) ≤ dfeLyapunov p (x c) := by
    intro c d hc hcd hgt
    let g : ℝ → ℝ := fun t =>
      E[x t] + dfeCI p * I[x t] + dfeCL p * L[x t] + dfeCS p * (S[x t] - S0 p)
    have hg_eq : ∀ t ∈ Ico c d, dfeLyapunov p (x t) = g t := fun t ht => by
      simp only [dfeLyapunov, g, max_eq_left (sub_nonneg.2 (hgt t ht).le)]
    have hg_der : ∀ t, 0 ≤ t → HasDerivAt g
        (field p (x t) (Sum.inl (Sum.inl 0)) + dfeCI p * field p (x t) (Sum.inl (Sum.inr 0)) +
          dfeCL p * field p (x t) (Sum.inl (Sum.inr 1)) +
          dfeCS p * field p (x t) (Sum.inr 0)) t := fun t ht =>
      ((((hasDerivAt_pi.1 (hx t ht) (Sum.inl (Sum.inl 0))).add
        ((hasDerivAt_pi.1 (hx t ht) (Sum.inl (Sum.inr 0))).const_mul _)).add
        ((hasDerivAt_pi.1 (hx t ht) (Sum.inl (Sum.inr 1))).const_mul _)).add
        (((hasDerivAt_pi.1 (hx t ht) (Sum.inr 0)).sub_const _).const_mul _))
    have hanti : AntitoneOn g (Icc c d) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c d)
        (fun t ht => (hg_der t (by linarith [ht.1])).continuousAt.continuousWithinAt)
        (fun t ht => (hg_der t (by linarith [(interior_subset ht).1])).hasDerivWithinAt)
        (fun t ht => ?_)
      rw [interior_Icc] at ht
      have ht_ico : t ∈ Ico c d := ⟨ht.1.le, ht.2⟩
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have hxt := hxK t ht0
      rw [dfe_infected_deriv_eq hp (x t)]
      have hE_term : (p.α + p.ε₁ + p.μ) * (R0 p - 1) * E[x t] ≤ 0 := by
        have hpos : 0 ≤ p.α + p.ε₁ + p.μ := by
          have := hp.α_pos; have := hp.ε₁_nonneg; have := hp.μ_pos; positivity
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpos (sub_nonpos.2 hR))
          (hxt.1 (Sum.inl (Sum.inl 0)))
      have hIL_le : I[x t] + L[x t] ≤ 1 := by
        have hI1 := hxt.1 (Sum.inl (Sum.inr 0))
        have hL1 := hxt.1 (Sum.inl (Sum.inr 1))
        have hsum : ∑ i, x t i = E[x t] + I[x t] + L[x t] + S[x t] + V[x t] := by
          simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]; ring
        linarith [hxt.2, hxt.1 (Sum.inl (Sum.inl 0)), hxt.1 (Sum.inr 0), hxt.1 (Sum.inr 1)]
      have hIL_nn : 0 ≤ I[x t] + L[x t] :=
        add_nonneg (hxt.1 (Sum.inl (Sum.inr 0))) (hxt.1 (Sum.inl (Sum.inr 1)))
      have hS_pos : 0 ≤ S[x t] - S0 p := sub_nonneg.2 (hgt t ht_ico).le
      have hpool := pool_sub_le_of_mem_feasible hp hxt
      have hβ_term : p.β * (S[x t] + p.κ * V[x t] - susceptiblePool p) * (I[x t] + L[x t]) ≤
          p.β * (1 - p.κ) * (S[x t] - S0 p) := by
        calc p.β * (S[x t] + p.κ * V[x t] - susceptiblePool p) * (I[x t] + L[x t])
            ≤ p.β * ((1 - p.κ) * (S[x t] - S0 p)) * (I[x t] + L[x t]) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpool hp.β_nonneg) hIL_nn
          _ = (p.β * (1 - p.κ) * (S[x t] - S0 p)) * (I[x t] + L[x t]) := by ring
          _ ≤ (p.β * (1 - p.κ) * (S[x t] - S0 p)) * 1 :=
              mul_le_mul_of_nonneg_left hIL_le
                (mul_nonneg (mul_nonneg hp.β_nonneg (sub_nonneg.2 hp.κ_le_one)) hS_pos)
          _ = p.β * (1 - p.κ) * (S[x t] - S0 p) := mul_one _
      have hS_term : dfeCS p * field p (x t) (Sum.inr 0) ≤
          -(p.β * (1 - p.κ) * (S[x t] - S0 p)) := by
        have h1 := mul_le_mul_of_nonneg_left (field_S_le_of_mem_feasible hp hxt) (dfeCS_nonneg hp)
        have h2 : dfeCS p * (-(p.ε + p.ω + p.μ) * (S[x t] - S0 p)) =
            -(p.β * (1 - p.κ) * (S[x t] - S0 p)) := by
          rw [dfeCS]
          have hd := (denom_pos hp).ne'
          field_simp
        linarith
      linarith
    rcases eq_or_lt_of_le hcd with rfl | hlt
    · exact le_rfl
    · have hc_eq : dfeLyapunov p (x c) = g c := hg_eq c ⟨le_rfl, hlt⟩
      have hd_eq : dfeLyapunov p (x d) ≤ g d := by
        simp only [dfeLyapunov, g]
        rcases le_or_gt (S[x d] - S0 p) 0 with hd0 | hd0
        · rw [max_eq_right hd0]
          have hS_lim : S0 p ≤ S[x d] := by
            have hcontS : ContinuousOn (fun t => S[x t]) (Icc c d) :=
              (continuous_apply (Sum.inr 0)).comp_continuousOn (hxc.mono (Icc_subset_Ici_self.trans
                (Ici_subset_Ici.2 hc)))
            have hcl : IsClosed {y : ℝ | S0 p ≤ y} := isClosed_Ici
            have hmem : ∀ t ∈ Ico c d, S[x t] ∈ {y : ℝ | S0 p ≤ y} := fun t ht => (hgt t ht).le
            have hlim : Tendsto (fun t => S[x t]) (𝓝[Ico c d] d) (𝓝 (S[x d])) :=
              (hcontS d ⟨hlt.le, le_rfl⟩).mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)
            have hne : (𝓝[Ico c d] d).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.1
                (by rw [closure_Ico hlt.ne]; exact ⟨hlt.le, le_rfl⟩)
            exact hcl.mem_of_tendsto hlim (eventually_nhdsWithin_of_forall hmem)
          have : S[x d] - S0 p = 0 := by linarith
          simp [this]
        · rw [max_eq_left hd0.le]
      exact hd_eq.trans ((hanti ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩ hcd).trans_eq hc_eq.symm)
  have hsub2 : ∀ c d, 0 ≤ c → c ≤ d → S[x c] ≤ S0 p →
      dfeLyapunov p (x d) ≤ dfeLyapunov p (x c) := by
    intro c d hc hcd hSc
    have hS_le : ∀ t ∈ Icc c d, S[x t] ≤ S0 p := fun t ht => by
      have h1 := S_sub_S0_le_of_isIntegralCurveOn hp (fun r hr => hx r (by linarith))
        (fun r hr => hxK r (by linarith)) ht.1
      have h2 : (S[x c] - S0 p) * exp (-(p.ε + p.ω + p.μ) * (t - c)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hSc) (exp_pos _).le
      linarith
    let g : ℝ → ℝ := fun t => E[x t] + dfeCI p * I[x t] + dfeCL p * L[x t]
    have hg_eq : ∀ t ∈ Icc c d, dfeLyapunov p (x t) = g t := fun t ht => by
      simp only [dfeLyapunov, g, max_eq_right (sub_nonpos.2 (hS_le t ht)), mul_zero, add_zero]
    have hg_der : ∀ t, 0 ≤ t → HasDerivAt g
        (field p (x t) (Sum.inl (Sum.inl 0)) + dfeCI p * field p (x t) (Sum.inl (Sum.inr 0)) +
          dfeCL p * field p (x t) (Sum.inl (Sum.inr 1))) t := fun t ht =>
      (((hasDerivAt_pi.1 (hx t ht) (Sum.inl (Sum.inl 0))).add
        ((hasDerivAt_pi.1 (hx t ht) (Sum.inl (Sum.inr 0))).const_mul _)).add
        ((hasDerivAt_pi.1 (hx t ht) (Sum.inl (Sum.inr 1))).const_mul _))
    have hanti : AntitoneOn g (Icc c d) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c d)
        (fun t ht => (hg_der t (by linarith [ht.1])).continuousAt.continuousWithinAt)
        (fun t ht => (hg_der t (by linarith [(interior_subset ht).1])).hasDerivWithinAt)
        (fun t ht => ?_)
      have ht_icc : t ∈ Icc c d := interior_subset ht
      have ht0 : 0 ≤ t := by linarith [ht_icc.1]
      have hxt := hxK t ht0
      rw [dfe_infected_deriv_eq hp (x t)]
      have hE_term : (p.α + p.ε₁ + p.μ) * (R0 p - 1) * E[x t] ≤ 0 := by
        have hpos : 0 ≤ p.α + p.ε₁ + p.μ := by
          have := hp.α_pos; have := hp.ε₁_nonneg; have := hp.μ_pos; positivity
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpos (sub_nonpos.2 hR))
          (hxt.1 (Sum.inl (Sum.inl 0)))
      have hpool : S[x t] + p.κ * V[x t] - susceptiblePool p ≤ 0 :=
        (pool_sub_le_of_mem_feasible hp hxt).trans (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.2 hp.κ_le_one) (sub_nonpos.2 (hS_le t ht_icc)))
      have hIL_nn : 0 ≤ I[x t] + L[x t] :=
        add_nonneg (hxt.1 (Sum.inl (Sum.inr 0))) (hxt.1 (Sum.inl (Sum.inr 1)))
      have hβ_term : p.β * (S[x t] + p.κ * V[x t] - susceptiblePool p) * (I[x t] + L[x t]) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp.β_nonneg hpool) hIL_nn
      linarith
    rw [hg_eq c ⟨le_rfl, hcd⟩, hg_eq d ⟨hcd, le_rfl⟩]
    exact hanti ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩ hcd
  intro a ha b hb hab
  rcases le_or_gt (S[x a]) (S0 p) with hSa | hSa
  · exact hsub2 a b ha hab hSa
  · by_cases hall : ∀ t ∈ Ico a b, S0 p < S[x t]
    · exact hsub1 a b ha hab hall
    · push Not at hall
      obtain ⟨t₀, ht₀, hSt₀⟩ := hall
      let Tset : Set ℝ := {t ∈ Icc a b | S[x t] ≤ S0 p}
      have hT_nonempty : Tset.Nonempty := ⟨t₀, ⟨ht₀.1, ht₀.2.le⟩, hSt₀⟩
      let t₁ := sInf Tset
      have hcontS : ContinuousOn (fun t => S[x t]) (Icc a b) :=
        (continuous_apply (Sum.inr 0)).comp_continuousOn
          (hxc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha)))
      have hT_closed : IsClosed Tset :=
        hcontS.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have ht₁_mem : t₁ ∈ Tset :=
        hT_closed.csInf_mem hT_nonempty ⟨a, fun t (ht : t ∈ Tset) => ht.1.1⟩
      have ht₁_ico : ∀ t ∈ Ico a t₁, S0 p < S[x t] := by
        intro t ht
        by_contra hle
        push Not at hle
        have ht_mem : t ∈ Tset := ⟨⟨ht.1, ht.2.le.trans ht₁_mem.1.2⟩, hle⟩
        have := csInf_le ⟨a, fun s (hs : s ∈ Tset) => hs.1.1⟩ ht_mem
        linarith [ht.2]
      exact (hsub2 t₁ b (ha.trans ht₁_mem.1.1) ht₁_mem.1.2 ht₁_mem.2).trans
        (hsub1 a t₁ ha ht₁_mem.1.1 ht₁_ico)

private theorem dfe_tendsto {p : Params} (hp : p.IsAdmissible) (hR : R0 p ≤ 1)
    {x : ℝ → State} (hx : IsSolution p x) (hx0 : x 0 ∈ feasible) :
    Tendsto x atTop (𝓝 (dfe p)) := by
  obtain ⟨L, hL⟩ := field_lipschitzOn_feasible p
  have hL_las := lasalle_invariant_of_antitoneOn feasible_isCompact hL
    (isForwardInvariant_feasible hp) (isSolution_to_integralCurveOn hx)
    (fun t ht => hx.mem_feasible hp hx0 ht)
    (fun y _ => (dfeLyapunov_continuous (p := p)).continuousAt)
    (dfeLyapunov_antitone hp hR hx hx0) (Z := {dfe p}) (fun y hy φ hφ hφ0 hφK hV => ?_)
  · exact tendsto_nhds.2 fun U hU hxU =>
      hL_las.2.2 U hU (largestInvariantSubset_subset.trans (singleton_subset_iff.2 hxU))
  · have hφd : ∀ t, HasDerivAt φ (field p (φ t)) t := hφ
    have hS_le : ∀ t, S[φ t] ≤ S0 p := S_le_S0_of_entire hp hφ hφK
    have hV_eq : ∀ t, E[φ t] + dfeCI p * I[φ t] + dfeCL p * L[φ t] = dfeLyapunov p y := by
      intro t
      have := hV t
      simp only [dfeLyapunov, max_eq_right (sub_nonpos.2 (hS_le t)), mul_zero, add_zero] at this
      exact this
    have hV_der0 : ∀ t, (p.α + p.ε₁ + p.μ) * (R0 p - 1) * E[φ t] +
        p.β * (S[φ t] + p.κ * V[φ t] - susceptiblePool p) * (I[φ t] + L[φ t]) = 0 := by
      intro t
      have hd : HasDerivAt (fun s => E[φ s] + dfeCI p * I[φ s] + dfeCL p * L[φ s])
          (field p (φ t) (Sum.inl (Sum.inl 0)) + dfeCI p * field p (φ t) (Sum.inl (Sum.inr 0)) +
            dfeCL p * field p (φ t) (Sum.inl (Sum.inr 1))) t :=
        (((hasDerivAt_pi.1 (hφd t) (Sum.inl (Sum.inl 0))).add
          ((hasDerivAt_pi.1 (hφd t) (Sum.inl (Sum.inr 0))).const_mul _)).add
          ((hasDerivAt_pi.1 (hφd t) (Sum.inl (Sum.inr 1))).const_mul _))
      have hd0 : HasDerivAt (fun _ : ℝ => dfeLyapunov p y) 0 t := hasDerivAt_const t _
      have heq := hd.unique (hd0.congr_of_eventuallyEq (Eventually.of_forall hV_eq))
      rw [← dfe_infected_deriv_eq hp (φ t)]
      exact heq
    have hIL_zero_all : ∀ t, I[φ t] + L[φ t] = 0 := by
      intro s
      by_cases hR1 : R0 p < 1
      · by_contra hs
        have hI_nn := (hφK s).1 (Sum.inl (Sum.inr 0))
        have hL_nn := (hφK s).1 (Sum.inl (Sum.inr 1))
        have hIL_pos : 0 < I[φ s] + L[φ s] := lt_of_le_of_ne (add_nonneg hI_nn hL_nn) (Ne.symm hs)
        -- Since `E[φ t] = 0` for all `t`, `I' = -(δ₁ + μ) I`, so `I[φ s] → 0` as `r → -∞`.
        have hE_all : ∀ t, E[φ t] = 0 := by
          intro t
          have hterm1 : (p.α + p.ε₁ + p.μ) * (R0 p - 1) * E[φ t] ≤ 0 := by
            have hpos : 0 ≤ p.α + p.ε₁ + p.μ := by
              have := hp.α_pos; have := hp.ε₁_nonneg; have := hp.μ_pos; positivity
            exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpos
              (sub_nonpos.2 hR)) ((hφK t).1 (Sum.inl (Sum.inl 0)))
          have hpool : S[φ t] + p.κ * V[φ t] - susceptiblePool p ≤ 0 :=
            (pool_sub_le_of_mem_feasible hp (hφK t)).trans
              (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hp.κ_le_one) (sub_nonpos.2 (hS_le t)))
          have hterm2 : p.β * (S[φ t] + p.κ * V[φ t] - susceptiblePool p) *
              (I[φ t] + L[φ t]) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp.β_nonneg hpool)
              (add_nonneg ((hφK t).1 (Sum.inl (Sum.inr 0))) ((hφK t).1 (Sum.inl (Sum.inr 1))))
          have h10 : (p.α + p.ε₁ + p.μ) * (R0 p - 1) * E[φ t] = 0 := by linarith [hV_der0 t]
          have hne : (p.α + p.ε₁ + p.μ) * (R0 p - 1) ≠ 0 :=
            mul_ne_zero (by have := hp.α_pos; have := hp.ε₁_nonneg; have := hp.μ_pos; positivity)
              (sub_ne_zero.2 hR1.ne)
          exact (mul_eq_zero.1 h10).resolve_left hne
        have hI_le : ∀ t, I[φ t] ≤ 0 := fun t => by
          by_contra hpos; push Not at hpos
          have hk : 0 < p.δ₁ + p.μ := by have := hp.δ₁_nonneg; have := hp.μ_pos; positivity
          have hsub : Tendsto (fun r : ℝ => t - r) atBot atTop := by
            simp only [sub_eq_add_neg]
            exact tendsto_const_nhds.add_atTop
              (tendsto_neg_atBot_atTop : Tendsto Neg.neg atBot (atTop : Filter ℝ))
          have hexp : Tendsto (fun r : ℝ => exp (-(p.δ₁ + p.μ) * (t - r))) atBot (𝓝 0) :=
            tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hk) hsub)
          obtain ⟨r, hlt, hr⟩ := ((tendsto_order.1 hexp).2 (I[φ t]) hpos).and
            (eventually_le_atBot t) |>.exists
          have hle := le_exp_neg_mul_of_le (u := fun u => I[φ u])
            (u' := fun u => field p (φ u) (Sum.inl (Sum.inr 0))) (a := r) (k := p.δ₁ + p.μ)
            (fun u _ => hasDerivAt_pi.1 (hφd u) (Sum.inl (Sum.inr 0))) (fun u _ => by
              dsimp only [field, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
              rw [hE_all u]; ring_nf; exact le_rfl) hr
          have hIr : I[φ r] ≤ 1 := coord_le_one (hφK r) (Sum.inl (Sum.inr 0))
          have hle2 := hle.trans (mul_le_of_le_one_left (exp_pos _).le hIr)
          linarith
        have hL_le : ∀ t, L[φ t] ≤ 0 := fun t => by
          by_contra hpos; push Not at hpos
          have hk : 0 < p.δ₂ + p.μ := by have := hp.δ₂_nonneg; have := hp.μ_pos; positivity
          have hsub : Tendsto (fun r : ℝ => t - r) atBot atTop := by
            simp only [sub_eq_add_neg]
            exact tendsto_const_nhds.add_atTop
              (tendsto_neg_atBot_atTop : Tendsto Neg.neg atBot (atTop : Filter ℝ))
          have hexp : Tendsto (fun r : ℝ => exp (-(p.δ₂ + p.μ) * (t - r))) atBot (𝓝 0) :=
            tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hk) hsub)
          obtain ⟨r, hlt, hr⟩ := ((tendsto_order.1 hexp).2 (L[φ t]) hpos).and
            (eventually_le_atBot t) |>.exists
          have hle := le_exp_neg_mul_of_le (u := fun u => L[φ u])
            (u' := fun u => field p (φ u) (Sum.inl (Sum.inr 1))) (a := r) (k := p.δ₂ + p.μ)
            (fun u _ => hasDerivAt_pi.1 (hφd u) (Sum.inl (Sum.inr 1))) (fun u _ => by
              simp only [field, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
                Matrix.cons_val_one]
              rw [hE_all u]; ring_nf; exact le_rfl) hr
          have hLr : L[φ r] ≤ 1 := coord_le_one (hφK r) (Sum.inl (Sum.inr 1))
          have hle2 := hle.trans (mul_le_of_le_one_left (exp_pos _).le hLr)
          linarith
        linarith [hI_le s, hL_le s]
      · have hR_eq : R0 p = 1 := le_antisymm hR (not_lt.1 hR1)
        have hβ_pos : 0 < p.β := by
          by_contra hβ0
          have hβ_eq : p.β = 0 := le_antisymm (not_lt.1 hβ0) hp.β_nonneg
          have hR_lt : R0 p < 1 := by
            simp only [R0, RI, RL, hβ_eq, zero_mul, zero_div, add_zero]
            exact RE_lt_one hp
          linarith
        by_contra hs
        have hV_der_s : p.β * (S[φ s] + p.κ * V[φ s] - susceptiblePool p) *
            (I[φ s] + L[φ s]) = 0 := by
          have := hV_der0 s
          rw [hR_eq, sub_self, mul_zero, zero_mul, zero_add] at this
          exact this
        have hpool_s : S[φ s] + p.κ * V[φ s] = susceptiblePool p := by
          have h1 := (mul_eq_zero.1 hV_der_s).resolve_right hs
          exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hβ_pos.ne')
        have hpool_eq : susceptiblePool p = (1 - p.κ) * S0 p + p.κ := by
          rw [susceptiblePool]; linear_combination p.κ * S0_add_V0 hp
        rw [hpool_eq] at hpool_s
        by_cases hκ0 : p.κ = 0
        · have hS_eq : S[φ s] = S0 p := by rw [hκ0] at hpool_s; linarith
          have hmax : IsMaxOn (fun u => S[φ u]) univ s := fun u _ => by
            simpa [hS_eq] using hS_le u
          have hdS : HasDerivAt (fun u => S[φ u]) (field p (φ s) (Sum.inr 0)) s :=
            hasDerivAt_pi.1 (hφd s) (Sum.inr 0)
          have hder0 : field p (φ s) (Sum.inr 0) = 0 :=
            IsLocalMax.hasDerivAt_eq_zero (hmax.isLocalMax Filter.univ_mem) hdS
          have hSV_s := S_add_V_le_one (hφK s)
          have hE_nn := (hφK s).1 (Sum.inl (Sum.inl 0))
          have hI_nn := (hφK s).1 (Sum.inl (Sum.inr 0))
          have hL_nn := (hφK s).1 (Sum.inl (Sum.inr 1))
          have hIL_pos : 0 < I[φ s] + L[φ s] := lt_of_le_of_ne (add_nonneg hI_nn hL_nn) (Ne.symm hs)
          have hS_pos : 0 < S0 p := S0_pos hp
          have hS_lt : field p (φ s) (Sum.inr 0) < 0 := by
            have h1 : field p (φ s) (Sum.inr 0) ≤
                -(p.ε + p.ω + p.μ) * (S[φ s] - S0 p) - p.β * S[φ s] * (I[φ s] + L[φ s]) := by
              have hS0_eq : (p.ε + p.ω + p.μ) * S0 p = p.ω + p.μ := by
                rw [S0, mul_div_cancel₀ _ (denom_pos hp).ne']
              have hρμE : 0 ≤ p.ρ * p.μ * E[φ s] :=
                mul_nonneg (mul_nonneg hp.ρ_nonneg hp.μ_pos.le) hE_nn
              have hωV : p.ω * V[φ s] ≤ p.ω * (1 - S[φ s]) :=
                mul_le_mul_of_nonneg_left (by linarith) hp.ω_nonneg
              change p.μ - p.ρ * p.μ * E[φ s] - p.β * S[φ s] * (I[φ s] + L[φ s]) +
                p.ω * V[φ s] - (p.ε + p.μ) * S[φ s] ≤ _
              linarith
            rw [hS_eq, sub_self, mul_zero, zero_sub] at h1
            have h2 : 0 < p.β * S0 p * (I[φ s] + L[φ s]) :=
              mul_pos (mul_pos hβ_pos hS_pos) hIL_pos
            linarith
          linarith
        · have hκ_pos : 0 < p.κ := lt_of_le_of_ne hp.κ_nonneg (Ne.symm hκ0)
          have hSV_s : S[φ s] + V[φ s] = 1 := by
            have hSV_le := S_add_V_le_one (hφK s)
            have hS_le_s := hS_le s
            nlinarith [hp.κ_le_one]
          have hsum : ∑ i, φ s i = E[φ s] + I[φ s] + L[φ s] + S[φ s] + V[φ s] := by
            simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]; ring
          have hE_s := (hφK s).1 (Sum.inl (Sum.inl 0))
          have hI_s := (hφK s).1 (Sum.inl (Sum.inr 0))
          have hL_s := (hφK s).1 (Sum.inl (Sum.inr 1))
          have hIL_0 : I[φ s] + L[φ s] = 0 := by linarith [(hφK s).2]
          exact hs hIL_0
    have hI_zero : ∀ t, I[φ t] = 0 := fun t =>
      le_antisymm (by linarith [hIL_zero_all t, (hφK t).1 (Sum.inl (Sum.inr 1))])
        ((hφK t).1 (Sum.inl (Sum.inr 0)))
    have hL_zero : ∀ t, L[φ t] = 0 := fun t =>
      le_antisymm (by linarith [hIL_zero_all t, (hφK t).1 (Sum.inl (Sum.inr 0))])
        ((hφK t).1 (Sum.inl (Sum.inr 1)))
    have hE_zero : ∀ t, E[φ t] = 0 := fun t => by
      have hdI : HasDerivAt (fun s => I[φ s]) (field p (φ t) (Sum.inl (Sum.inr 0))) t :=
        hasDerivAt_pi.1 (hφd t) (Sum.inl (Sum.inr 0))
      have hdL : HasDerivAt (fun s => L[φ s]) (field p (φ t) (Sum.inl (Sum.inr 1))) t :=
        hasDerivAt_pi.1 (hφd t) (Sum.inl (Sum.inr 1))
      have hI_der : field p (φ t) (Sum.inl (Sum.inr 0)) = 0 :=
        hdI.unique ((hasDerivAt_const t 0).congr_of_eventuallyEq (Eventually.of_forall hI_zero))
      have hL_der : field p (φ t) (Sum.inl (Sum.inr 1)) = 0 :=
        hdL.unique ((hasDerivAt_const t 0).congr_of_eventuallyEq (Eventually.of_forall hL_zero))
      dsimp only [field, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
        at hI_der hL_der
      rw [hI_zero t, mul_zero, sub_zero] at hI_der
      rw [hL_zero t, mul_zero, sub_zero] at hL_der
      have hαE : p.α * E[φ t] = 0 := by linarith
      exact (mul_eq_zero.1 hαE).resolve_left hp.α_pos.ne'
    have hSV_one : ∀ t, S[φ t] + V[φ t] = 1 := fun t => by
      by_contra hne
      have hlt : S[φ t] + V[φ t] < 1 := lt_of_le_of_ne (S_add_V_le_one (hφK t)) hne
      have hd : 0 < 1 - (S[φ t] + V[φ t]) := sub_pos.2 hlt
      have hsub : Tendsto (fun s : ℝ => t - s) atBot atTop := by
        simp only [sub_eq_add_neg]
        exact tendsto_const_nhds.add_atTop
          (tendsto_neg_atBot_atTop : Tendsto Neg.neg atBot (atTop : Filter ℝ))
      have hexp : Tendsto (fun s : ℝ => exp (-p.μ * (t - s))) atBot (𝓝 0) :=
        tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hp.μ_pos) hsub)
      obtain ⟨s, hlt_exp, hs⟩ := ((tendsto_order.1 hexp).2 (1 - (S[φ t] + V[φ t])) hd).and
        (eventually_le_atBot t) |>.exists
      have hle := le_exp_neg_mul_of_le (u := fun u => 1 - (S[φ u] + V[φ u]))
        (u' := fun u => -(field p (φ u) (Sum.inr 0) + field p (φ u) (Sum.inr 1))) (a := s)
        (k := p.μ) (fun u _ => ((hasDerivAt_pi.1 (hφd u) (Sum.inr 0)).add
          (hasDerivAt_pi.1 (hφd u) (Sum.inr 1))).const_sub 1)
        (fun u _ => by
          dsimp only [field, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hE_zero u, hI_zero u, hL_zero u]; ring_nf; exact le_rfl) hs
      have h1s : 1 - (S[φ s] + V[φ s]) ≤ 1 := by
        linarith [(hφK s).1 (Sum.inr 0), (hφK s).1 (Sum.inr 1)]
      have hle2 := hle.trans (mul_le_of_le_one_left (exp_pos _).le h1s)
      linarith
    have hS_eq : S[φ 0] = S0 p := by
      by_contra hne
      have hlt : S[φ 0] < S0 p := lt_of_le_of_ne (hS_le 0) hne
      have hd : 0 < S0 p - S[φ 0] := sub_pos.2 hlt
      have hsub : Tendsto (fun s : ℝ => 0 - s) atBot atTop := by
        simp only [sub_eq_add_neg]
        exact tendsto_const_nhds.add_atTop
          (tendsto_neg_atBot_atTop : Tendsto Neg.neg atBot (atTop : Filter ℝ))
      have hexp : Tendsto (fun s : ℝ => exp (-(p.ε + p.ω + p.μ) * (0 - s))) atBot (𝓝 0) :=
        tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 (denom_pos hp)) hsub)
      obtain ⟨s, hlt_exp, hs⟩ := ((tendsto_order.1 hexp).2 (S0 p - S[φ 0]) hd).and
        (eventually_le_atBot 0) |>.exists
      have hle := le_exp_neg_mul_of_le (u := fun u => S0 p - S[φ u])
        (u' := fun u => -field p (φ u) (Sum.inr 0)) (a := s) (k := p.ε + p.ω + p.μ)
        (fun u _ => (hasDerivAt_pi.1 (hφd u) (Sum.inr 0)).const_sub (S0 p))
        (fun u _ => by
          have hV_u : V[φ u] = 1 - S[φ u] := by linarith [hSV_one u]
          have hS0_eq : (p.ε + p.ω + p.μ) * S0 p = p.ω + p.μ := by
            rw [S0, mul_div_cancel₀ _ (denom_pos hp).ne']
          dsimp only [field, Sum.elim_inr, Matrix.cons_val_zero]
          rw [hE_zero u, hI_zero u, hL_zero u, hV_u]
          linarith) hs
      have h1s : S0 p - S[φ s] ≤ 1 := by
        have hS01 : S0 p ≤ 1 := by
          simpa [dfe] using coord_le_one (dfe_mem_feasible hp) (Sum.inr 0)
        linarith [(hφK s).1 (Sum.inr 0), hS01]
      have hle2 := hle.trans (mul_le_of_le_one_left (exp_pos _).le h1s)
      linarith
    have hV_eq_0 : V[φ 0] = V0 p := by linarith [hSV_one 0, S0_add_V0 hp]
    rw [mem_singleton_iff, ← hφ0]
    refine funext_iff.2 ?_
    simp only [Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two, dfe, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨hE_zero 0, hI_zero 0, hL_zero 0⟩, hS_eq, hV_eq_0⟩

private noncomputable def dfeCInf (p : Params) : ℝ := 1 + dfeCI p + dfeCL p + dfeCS p
private noncomputable def dfeCW (p : Params) : ℝ := p.ρ * p.μ + p.ε₁ + 2 * (p.β + p.κ * p.β)
private noncomputable def dfeCSB (p : Params) : ℝ := p.ρ * p.μ + 2 * p.β
private noncomputable def dfeKI (p : Params) : ℝ := 1 + p.α * p.γ / (p.δ₁ + p.μ) * dfeCInf p
private noncomputable def dfeKL (p : Params) : ℝ := 1 + p.α * (1 - p.γ) / (p.δ₂ + p.μ) * dfeCInf p
private noncomputable def dfeKInf (p : Params) : ℝ := max (dfeCInf p) (max (dfeKI p) (dfeKL p))
private noncomputable def dfeKW (p : Params) : ℝ := 2 + dfeCW p * dfeKInf p / p.μ
private noncomputable def dfeKU (p : Params) : ℝ :=
  1 + (p.ω * dfeKW p + dfeCSB p * dfeKInf p) / (p.ε + p.ω + p.μ)
private noncomputable def dfeKTot (p : Params) : ℝ :=
  max (dfeKInf p) (max (dfeKU p) (dfeKW p + dfeKU p))

private theorem dfe_lyapunovStable {p : Params} (hp : p.IsAdmissible) (hR : R0 p ≤ 1) :
    ∀ η > 0, ∃ δ > 0, ∀ x : ℝ → State, IsSolution p x → x 0 ∈ feasible →
      ‖x 0 - dfe p‖ < δ → ∀ t, 0 ≤ t → ‖x t - dfe p‖ < η := by
  intro η hη
  have hC_inf_pos : 0 < dfeCInf p := by
    have := dfeCI_nonneg hp; have := dfeCL_nonneg hp; have := dfeCS_nonneg hp
    unfold dfeCInf; positivity
  have hC_w_nonneg : 0 ≤ dfeCW p := by
    have := hp.ρ_nonneg; have := hp.μ_pos; have := hp.ε₁_nonneg; have := hp.β_nonneg
    have := hp.κ_nonneg; unfold dfeCW; positivity
  have hC_S_nonneg : 0 ≤ dfeCSB p := by
    have := hp.ρ_nonneg; have := hp.μ_pos; have := hp.β_nonneg; unfold dfeCSB; positivity
  have hK_inf_nn : 0 ≤ dfeKInf p := le_trans hC_inf_pos.le (le_max_left _ _)
  have hK_w_nn : 0 ≤ dfeKW p := by have := hp.μ_pos; unfold dfeKW; positivity
  have hK_u_nn : 0 ≤ dfeKU p := by
    have := hp.ω_nonneg; have := denom_pos hp; unfold dfeKU; positivity
  have hK_tot_pos : 0 < dfeKTot p := by
    have h1 : 1 ≤ dfeKU p := by
      unfold dfeKU
      exact le_add_of_nonneg_right (div_nonneg (add_nonneg
        (mul_nonneg hp.ω_nonneg hK_w_nn) (mul_nonneg hC_S_nonneg hK_inf_nn)) (denom_pos hp).le)
    unfold dfeKTot
    linarith [le_max_left (dfeKU p) (dfeKW p + dfeKU p),
      le_max_right (dfeKInf p) (max (dfeKU p) (dfeKW p + dfeKU p))]
  refine ⟨η / dfeKTot p, div_pos hη hK_tot_pos, fun x hx hx0 hδ t ht => ?_⟩
  have hxK : ∀ s, 0 ≤ s → x s ∈ feasible := fun s hs => hx.mem_feasible hp hx0 hs
  have h0_coord : ∀ i, |x 0 i - dfe p i| ≤ ‖x 0 - dfe p‖ := fun i => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x 0 - dfe p) i
  have hE0 : E[x 0] ≤ ‖x 0 - dfe p‖ := by
    have h := h0_coord (Sum.inl (Sum.inl 0))
    dsimp only [dfe, Sum.elim_inl, Pi.zero_apply] at h
    rw [sub_zero, abs_of_nonneg (hx0.1 _)] at h
    exact h
  have hI0 : I[x 0] ≤ ‖x 0 - dfe p‖ := by
    have h := h0_coord (Sum.inl (Sum.inr 0))
    dsimp only [dfe, Sum.elim_inl, Pi.zero_apply] at h
    rw [sub_zero, abs_of_nonneg (hx0.1 _)] at h
    exact h
  have hL0 : L[x 0] ≤ ‖x 0 - dfe p‖ := by
    have h := h0_coord (Sum.inl (Sum.inr 1))
    dsimp only [dfe, Sum.elim_inl, Pi.zero_apply] at h
    rw [sub_zero, abs_of_nonneg (hx0.1 _)] at h
    exact h
  have hS0 : |S[x 0] - S0 p| ≤ ‖x 0 - dfe p‖ := by
    simpa [dfe] using h0_coord (Sum.inr 0)
  have hV0 : |V[x 0] - V0 p| ≤ ‖x 0 - dfe p‖ := by
    simpa [dfe] using h0_coord (Sum.inr 1)
  have hlyap0 : dfeLyapunov p (x 0) ≤ (dfeCInf p) * ‖x 0 - dfe p‖ := by
    have hmax : max (S[x 0] - S0 p) 0 ≤ ‖x 0 - dfe p‖ :=
      max_le ((le_abs_self _).trans hS0) (norm_nonneg _)
    simp only [dfeLyapunov, dfeCInf]
    nlinarith [dfeCI_nonneg hp, dfeCL_nonneg hp, dfeCS_nonneg hp]
  have hE_all : ∀ s, 0 ≤ s → E[x s] ≤ (dfeCInf p) * ‖x 0 - dfe p‖ := fun s hs => by
    have hanti := dfeLyapunov_antitone hp hR hx hx0 hs (le_refl 0) |> fun _ =>
      dfeLyapunov_antitone hp hR hx hx0 (le_refl 0) hs hs
    have hEs : E[x s] ≤ dfeLyapunov p (x s) := by
      have h1 := mul_nonneg (dfeCI_nonneg hp) ((hxK s hs).1 (Sum.inl (Sum.inr 0)))
      have h2 := mul_nonneg (dfeCL_nonneg hp) ((hxK s hs).1 (Sum.inl (Sum.inr 1)))
      have h3 := mul_nonneg (dfeCS_nonneg hp) (le_max_right (S[x s] - S0 p) 0)
      simp only [dfeLyapunov]; linarith
    exact hEs.trans (hanti.trans hlyap0)
  have hI_all : ∀ s, 0 ≤ s → I[x s] ≤ (dfeKI p) * ‖x 0 - dfe p‖ := fun s hs => by
    have hk : 0 < p.δ₁ + p.μ := by have := hp.δ₁_nonneg; have := hp.μ_pos; positivity
    have hM : 0 ≤ p.α * p.γ * ((dfeCInf p) * ‖x 0 - dfe p‖) :=
      mul_nonneg (mul_nonneg hp.α_pos.le hp.γ_nonneg) (mul_nonneg hC_inf_pos.le (norm_nonneg _))
    have habs := abs_le_of_abs_deriv_add_le (u := fun r => I[x r])
      (u' := fun r => field p (x r) (Sum.inl (Sum.inr 0))) hk hM
      (fun r hr => hasDerivAt_pi.1 (hx r hr) (Sum.inl (Sum.inr 0))) (fun r hr => by
      dsimp only [field, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
      rw [sub_add_cancel, abs_of_nonneg (mul_nonneg (mul_nonneg hp.α_pos.le hp.γ_nonneg)
        ((hxK r hr).1 _))]
      exact mul_le_mul_of_nonneg_left (hE_all r hr) (mul_nonneg hp.α_pos.le hp.γ_nonneg)) hs
    have hle := (le_abs_self _).trans habs
    have h1 : |I[x 0]| + p.α * p.γ * ((dfeCInf p) * ‖x 0 - dfe p‖) / (p.δ₁ + p.μ) ≤
        (dfeKI p) * ‖x 0 - dfe p‖ := by
      rw [abs_of_nonneg (hx0.1 _)]
      simp only [dfeKI]
      nlinarith [hI0, show p.α * p.γ * ((dfeCInf p) * ‖x 0 - dfe p‖) / (p.δ₁ + p.μ) =
        p.α * p.γ / (p.δ₁ + p.μ) * (dfeCInf p) * ‖x 0 - dfe p‖ by ring]
    exact hle.trans h1
  have hL_all : ∀ s, 0 ≤ s → L[x s] ≤ (dfeKL p) * ‖x 0 - dfe p‖ := fun s hs => by
    have hk : 0 < p.δ₂ + p.μ := by have := hp.δ₂_nonneg; have := hp.μ_pos; positivity
    have hM : 0 ≤ p.α * (1 - p.γ) * ((dfeCInf p) * ‖x 0 - dfe p‖) :=
      mul_nonneg (mul_nonneg hp.α_pos.le (sub_nonneg.2 hp.γ_le_one))
        (mul_nonneg hC_inf_pos.le (norm_nonneg _))
    have habs := abs_le_of_abs_deriv_add_le (u := fun r => L[x r])
      (u' := fun r => field p (x r) (Sum.inl (Sum.inr 1))) hk hM
      (fun r hr => hasDerivAt_pi.1 (hx r hr) (Sum.inl (Sum.inr 1))) (fun r hr => by
      simp only [field, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [sub_add_cancel, abs_of_nonneg (mul_nonneg (mul_nonneg hp.α_pos.le
        (sub_nonneg.2 hp.γ_le_one)) ((hxK r hr).1 _))]
      exact mul_le_mul_of_nonneg_left (hE_all r hr)
        (mul_nonneg hp.α_pos.le (sub_nonneg.2 hp.γ_le_one))) hs
    have hle := (le_abs_self _).trans habs
    have h1 : |L[x 0]| + p.α * (1 - p.γ) * ((dfeCInf p) * ‖x 0 - dfe p‖) / (p.δ₂ + p.μ) ≤
        (dfeKL p) * ‖x 0 - dfe p‖ := by
      rw [abs_of_nonneg (hx0.1 _)]
      simp only [dfeKL]; nlinarith [hL0, show p.α * (1 - p.γ) * ((dfeCInf p) * ‖x 0 - dfe p‖) /
        (p.δ₂ + p.μ) = p.α * (1 - p.γ) / (p.δ₂ + p.μ) * (dfeCInf p) * ‖x 0 - dfe p‖ by ring]
    exact hle.trans h1
  have hE_k : ∀ s, 0 ≤ s → E[x s] ≤ (dfeKInf p) * ‖x 0 - dfe p‖ := fun s hs =>
    (hE_all s hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hI_k : ∀ s, 0 ≤ s → I[x s] ≤ (dfeKInf p) * ‖x 0 - dfe p‖ := fun s hs =>
    (hI_all s hs).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  have hL_k : ∀ s, 0 ≤ s → L[x s] ≤ (dfeKInf p) * ‖x 0 - dfe p‖ := fun s hs =>
    (hL_all s hs).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))
  let w : ℝ → ℝ := fun r => (S[x r] - S0 p) + (V[x r] - V0 p)
  have hw_all : ∀ s, 0 ≤ s → |w s| ≤ (dfeKW p) * ‖x 0 - dfe p‖ := fun s hs => by
    have hM : 0 ≤ (dfeCW p) * ((dfeKInf p) * ‖x 0 - dfe p‖) :=
      mul_nonneg hC_w_nonneg (mul_nonneg hK_inf_nn (norm_nonneg _))
    have habs := abs_le_of_abs_deriv_add_le (u := w)
      (u' := fun r => field p (x r) (Sum.inr 0) + field p (x r) (Sum.inr 1)) hp.μ_pos hM
      (fun r hr => ((hasDerivAt_pi.1 (hx r hr) (Sum.inr 0)).sub_const _).add
        ((hasDerivAt_pi.1 (hx r hr) (Sum.inr 1)).sub_const _)) (fun r hr => by
      have h1 : field p (x r) (Sum.inr 0) + field p (x r) (Sum.inr 1) + p.μ * w r =
          -p.ρ * p.μ * E[x r] + p.ε₁ * E[x r] -
            p.β * (S[x r] + p.κ * V[x r]) * (I[x r] + L[x r]) := by
        dsimp only [field, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, w]
        have hSV0 : p.μ * (S0 p + V0 p) = p.μ := by rw [S0_add_V0 hp, mul_one]
        linarith
      rw [h1]
      have hxr := hxK r hr
      have hS1 : S[x r] ≤ 1 := coord_le_one hxr (Sum.inr 0)
      have hV1 : V[x r] ≤ 1 := coord_le_one hxr (Sum.inr 1)
      have hS_nn := hxr.1 (Sum.inr 0); have hV_nn := hxr.1 (Sum.inr 1)
      have hE_nn := hxr.1 (Sum.inl (Sum.inl 0))
      have hI_nn := hxr.1 (Sum.inl (Sum.inr 0)); have hL_nn := hxr.1 (Sum.inl (Sum.inr 1))
      have hIL_le : I[x r] + L[x r] ≤ 2 * ((dfeKInf p) * ‖x 0 - dfe p‖) := by
        linarith [hI_k r hr, hL_k r hr]
      have hSV_le1 : S[x r] + p.κ * V[x r] ≤ 2 := by nlinarith [hp.κ_le_one]
      have hβ_le : p.β * (S[x r] + p.κ * V[x r]) * (I[x r] + L[x r]) ≤
          2 * (p.β + p.κ * p.β) * ((dfeKInf p) * ‖x 0 - dfe p‖) := by
        have h1 : S[x r] + p.κ * V[x r] ≤ 1 + p.κ := by nlinarith [hp.κ_nonneg]
        have h2 : p.β * (S[x r] + p.κ * V[x r]) ≤ p.β + p.κ * p.β := by
          nlinarith [hp.β_nonneg]
        calc p.β * (S[x r] + p.κ * V[x r]) * (I[x r] + L[x r])
            ≤ (p.β + p.κ * p.β) * (2 * ((dfeKInf p) * ‖x 0 - dfe p‖)) :=
              mul_le_mul h2 hIL_le (add_nonneg hI_nn hL_nn)
                (add_nonneg hp.β_nonneg (mul_nonneg hp.κ_nonneg hp.β_nonneg))
          _ = 2 * (p.β + p.κ * p.β) * ((dfeKInf p) * ‖x 0 - dfe p‖) := by ring
      have hCw_eq : (dfeCW p) * ((dfeKInf p) * ‖x 0 - dfe p‖) =
          p.ρ * p.μ * ((dfeKInf p) * ‖x 0 - dfe p‖) + p.ε₁ * ((dfeKInf p) * ‖x 0 - dfe p‖) +
            2 * (p.β + p.κ * p.β) * ((dfeKInf p) * ‖x 0 - dfe p‖) := by
        simp only [dfeCW]; ring
      have hK_nn : 0 ≤ (dfeKInf p) * ‖x 0 - dfe p‖ := mul_nonneg hK_inf_nn (norm_nonneg _)
      have hρ_k : 0 ≤ p.ρ * p.μ * ((dfeKInf p) * ‖x 0 - dfe p‖) :=
        mul_nonneg (mul_nonneg hp.ρ_nonneg hp.μ_pos.le) hK_nn
      have hε_k : 0 ≤ p.ε₁ * ((dfeKInf p) * ‖x 0 - dfe p‖) := mul_nonneg hp.ε₁_nonneg hK_nn
      have hβ_k : 0 ≤ 2 * (p.β + p.κ * p.β) * ((dfeKInf p) * ‖x 0 - dfe p‖) :=
        mul_nonneg (mul_nonneg zero_le_two
          (add_nonneg hp.β_nonneg (mul_nonneg hp.κ_nonneg hp.β_nonneg))) hK_nn
      rw [abs_le, hCw_eq]
      constructor
      · have hE1 := mul_le_mul_of_nonneg_left (hE_k r hr) (mul_nonneg hp.ρ_nonneg hp.μ_pos.le)
        have hE2 : 0 ≤ p.ε₁ * E[x r] := mul_nonneg hp.ε₁_nonneg hE_nn
        have h1_le : p.ρ * p.μ * E[x r] + p.β * (S[x r] + p.κ * V[x r]) * (I[x r] + L[x r]) ≤
            p.ρ * p.μ * ((dfeKInf p) * ‖x 0 - dfe p‖) +
              2 * (p.β + p.κ * p.β) * ((dfeKInf p) * ‖x 0 - dfe p‖) := add_le_add hE1 hβ_le
        linarith only [h1_le, hE2, hε_k]
      · have hE1 : 0 ≤ p.ρ * p.μ * E[x r] :=
          mul_nonneg (mul_nonneg hp.ρ_nonneg hp.μ_pos.le) hE_nn
        have hE2 := mul_le_mul_of_nonneg_left (hE_k r hr) hp.ε₁_nonneg
        have hβ0 : 0 ≤ p.β * (S[x r] + p.κ * V[x r]) * (I[x r] + L[x r]) :=
          mul_nonneg (mul_nonneg hp.β_nonneg (add_nonneg hS_nn (mul_nonneg hp.κ_nonneg hV_nn)))
            (add_nonneg hI_nn hL_nn)
        linarith only [hE1, hE2, hβ0, hρ_k, hβ_k]) hs
    have hw0 : |w 0| ≤ 2 * ‖x 0 - dfe p‖ := by
      have h1 : |w 0| ≤ |S[x 0] - S0 p| + |V[x 0] - V0 p| := abs_add_le _ _
      linarith
    have hdiv : (dfeCW p) * ((dfeKInf p) * ‖x 0 - dfe p‖) / p.μ =
        ((dfeCW p) * (dfeKInf p) / p.μ) * ‖x 0 - dfe p‖ := by
      ring
    have hKW_eq : dfeKW p * ‖x 0 - dfe p‖ =
        2 * ‖x 0 - dfe p‖ + dfeCW p * dfeKInf p / p.μ * ‖x 0 - dfe p‖ := by
      simp only [dfeKW]; ring
    linarith [habs, hw0, hdiv, hKW_eq]
  let u : ℝ → ℝ := fun r => S[x r] - S0 p
  have hu_all : ∀ s, 0 ≤ s → |u s| ≤ (dfeKU p) * ‖x 0 - dfe p‖ := fun s hs => by
    have hk : 0 < p.ε + p.ω + p.μ := (denom_pos hp)
    have hM : 0 ≤ (p.ω * (dfeKW p) + (dfeCSB p) * (dfeKInf p)) * ‖x 0 - dfe p‖ :=
      mul_nonneg (add_nonneg (mul_nonneg hp.ω_nonneg hK_w_nn) (mul_nonneg hC_S_nonneg hK_inf_nn))
        (norm_nonneg _)
    have habs := abs_le_of_abs_deriv_add_le (u := u)
      (u' := fun r => field p (x r) (Sum.inr 0)) hk hM
      (fun r hr => (hasDerivAt_pi.1 (hx r hr) (Sum.inr 0)).sub_const _) (fun r hr => by
      have h1 : field p (x r) (Sum.inr 0) + (p.ε + p.ω + p.μ) * u r =
          p.ω * w r - p.ρ * p.μ * E[x r] - p.β * S[x r] * (I[x r] + L[x r]) := by
        dsimp only [field, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, u, w]
        have hω1 : p.ω * (S0 p + V0 p) = p.ω := by rw [S0_add_V0 hp, mul_one]
        have hS0_eq : (p.ε + p.ω + p.μ) * S0 p = p.ω + p.μ := by
          rw [S0, mul_div_cancel₀ _ (denom_pos hp).ne']
        linarith
      rw [h1]
      have hxr := hxK r hr
      have hS1 : S[x r] ≤ 1 := coord_le_one hxr (Sum.inr 0)
      have hS_nn := hxr.1 (Sum.inr 0); have hE_nn := hxr.1 (Sum.inl (Sum.inl 0))
      have hI_nn := hxr.1 (Sum.inl (Sum.inr 0)); have hL_nn := hxr.1 (Sum.inl (Sum.inr 1))
      have hw_le := abs_le.1 (hw_all r hr)
      have hωw : |p.ω * w r| ≤ p.ω * ((dfeKW p) * ‖x 0 - dfe p‖) := by
        rw [abs_mul, abs_of_nonneg hp.ω_nonneg]
        exact mul_le_mul_of_nonneg_left (hw_all r hr) hp.ω_nonneg
      have hE_le := mul_le_mul_of_nonneg_left (hE_k r hr) (mul_nonneg hp.ρ_nonneg hp.μ_pos.le)
      have hIL_le : I[x r] + L[x r] ≤ 2 * ((dfeKInf p) * ‖x 0 - dfe p‖) := by
        linarith [hI_k r hr, hL_k r hr]
      have hβ_le : p.β * S[x r] * (I[x r] + L[x r]) ≤
          2 * p.β * ((dfeKInf p) * ‖x 0 - dfe p‖) := by
        calc p.β * S[x r] * (I[x r] + L[x r])
            ≤ p.β * 1 * (2 * ((dfeKInf p) * ‖x 0 - dfe p‖)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hS1 hp.β_nonneg) hIL_le
                (add_nonneg hI_nn hL_nn) (mul_nonneg hp.β_nonneg zero_le_one)
          _ = 2 * p.β * ((dfeKInf p) * ‖x 0 - dfe p‖) := by ring
      have hωw_b := abs_le.1 hωw
      have hE0_nn : 0 ≤ p.ρ * p.μ * E[x r] :=
        mul_nonneg (mul_nonneg hp.ρ_nonneg hp.μ_pos.le) hE_nn
      have hβ0_nn : 0 ≤ p.β * S[x r] * (I[x r] + L[x r]) :=
        mul_nonneg (mul_nonneg hp.β_nonneg hS_nn) (add_nonneg hI_nn hL_nn)
      have hM_eq : (p.ω * (dfeKW p) + (dfeCSB p) * (dfeKInf p)) * ‖x 0 - dfe p‖ =
          p.ω * ((dfeKW p) * ‖x 0 - dfe p‖) + p.ρ * p.μ * ((dfeKInf p) * ‖x 0 - dfe p‖) +
            2 * p.β * ((dfeKInf p) * ‖x 0 - dfe p‖) := by
        simp only [dfeCSB]; ring
      have hK_nn : 0 ≤ (dfeKInf p) * ‖x 0 - dfe p‖ := mul_nonneg hK_inf_nn (norm_nonneg _)
      have hρ_k : 0 ≤ p.ρ * p.μ * ((dfeKInf p) * ‖x 0 - dfe p‖) :=
        mul_nonneg (mul_nonneg hp.ρ_nonneg hp.μ_pos.le) hK_nn
      have hβ_k : 0 ≤ 2 * p.β * ((dfeKInf p) * ‖x 0 - dfe p‖) :=
        mul_nonneg (mul_nonneg zero_le_two hp.β_nonneg) hK_nn
      rw [abs_le, hM_eq]
      constructor <;> linarith only [hωw_b.1, hωw_b.2, hE_le, hβ_le, hE0_nn, hβ0_nn, hρ_k, hβ_k]
      ) hs
    have hu0 : |u 0| ≤ ‖x 0 - dfe p‖ := hS0
    have hdiv : (p.ω * (dfeKW p) + (dfeCSB p) * (dfeKInf p)) * ‖x 0 - dfe p‖ / (p.ε + p.ω + p.μ) =
        ((p.ω * (dfeKW p) + (dfeCSB p) * (dfeKInf p)) / (p.ε + p.ω + p.μ)) *
          ‖x 0 - dfe p‖ := by ring
    have hKU_eq : dfeKU p * ‖x 0 - dfe p‖ = ‖x 0 - dfe p‖ +
        (p.ω * dfeKW p + dfeCSB p * dfeKInf p) / (p.ε + p.ω + p.μ) * ‖x 0 - dfe p‖ := by
      simp only [dfeKU]; ring
    linarith [habs, hu0, hdiv, hKU_eq]
  have hv_all : |V[x t] - V0 p| ≤ ((dfeKW p) + (dfeKU p)) * ‖x 0 - dfe p‖ := by
    have h1 : V[x t] - V0 p = w t - u t := by simp only [w, u]; ring
    rw [h1]
    have h2 : |w t - u t| ≤ |w t| + |u t| := abs_sub _ _
    linarith [hw_all t ht, hu_all t ht]
  rw [pi_norm_lt_iff hη]
  have hKδ : (dfeKTot p) * ‖x 0 - dfe p‖ < η := by
    calc (dfeKTot p) * ‖x 0 - dfe p‖ < (dfeKTot p) * (η / (dfeKTot p)) :=
          mul_lt_mul_of_pos_left hδ hK_tot_pos
      _ = η := mul_div_cancel₀ η hK_tot_pos.ne'
  simp only [Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two, Real.norm_eq_abs, Pi.sub_apply,
    dfe, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, sub_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [abs_of_nonneg ((hxK t ht).1 _)]
    exact (hE_k t ht).trans_lt ((mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg _)).trans_lt hKδ)
  · rw [abs_of_nonneg ((hxK t ht).1 _)]
    exact (hI_k t ht).trans_lt ((mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg _)).trans_lt hKδ)
  · rw [abs_of_nonneg ((hxK t ht).1 _)]
    exact (hL_k t ht).trans_lt ((mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg _)).trans_lt hKδ)
  · exact (hu_all t ht).trans_lt ((mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)).trans_lt hKδ)
  · exact hv_all.trans_lt ((mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)).trans_lt hKδ)

/-- **Theorem 2, global stability of the disease-free equilibrium.** For admissible parameters with
`R₀ ≤ 1`, the disease-free equilibrium `P₀` is stable for forward solutions in `Ω` (for every
`η > 0` there is `δ > 0` such that a forward solution starting in `Ω` within `δ` of `P₀` stays
within `η` of `P₀`), and every forward solution starting in `Ω` tends to `P₀`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 3, Theorem 2 and
Appendix B. -/
public theorem dfe_globallyStable {p : Params} (hp : p.IsAdmissible) (hR : R0 p ≤ 1) :
    (∀ η > 0, ∃ δ > 0, ∀ x : ℝ → State, IsSolution p x → x 0 ∈ feasible →
      ‖x 0 - dfe p‖ < δ → ∀ t, 0 ≤ t → ‖x t - dfe p‖ < η) ∧
    ∀ x : ℝ → State, IsSolution p x → x 0 ∈ feasible → Tendsto x atTop (𝓝 (dfe p)) :=
  ⟨dfe_lyapunovStable hp hR, fun _ hx hx0 => dfe_tendsto hp hR hx hx0⟩

end DFE

section Endemic

open MathlibExt.Biology.Epidemiology.SEIRVital hiding R0

private theorem two_le_add_inv {u : ℝ} (hu : 0 < u) : 2 ≤ u + u⁻¹ := by
  have h : 0 ≤ (u - 1) ^ 2 / u := div_nonneg (sq_nonneg _) hu.le
  have h1 : u + u⁻¹ - 2 = (u - 1) ^ 2 / u := by field_simp; ring
  linarith

private theorem four_le_add_of_mul_eq_one {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a * b * c * d = 1) : 4 ≤ a + b + c + d := by
  have hl : log a + log b + log c + log d = 0 := by
    rw [← Real.log_mul ha.ne' hb.ne', ← Real.log_mul (mul_pos ha hb).ne' hc.ne',
      ← Real.log_mul (mul_pos (mul_pos ha hb) hc).ne' hd.ne', h, log_one]
  linarith [Real.log_le_sub_one_of_pos ha, Real.log_le_sub_one_of_pos hb,
    Real.log_le_sub_one_of_pos hc, Real.log_le_sub_one_of_pos hd]

private theorem endemic_pos {p : Params} (hp : p.IsAdmissible) (hρ : p.ρ = 0)
    (hγ₀ : 0 < p.γ) (hγ₁ : p.γ < 1) (hR : 1 < R0 p)
    {xstar : State} (hxstar : xstar ∈ feasible) (hf : field p xstar = 0)
    (hE : 0 < E[xstar]) :
    0 < p.β ∧ 0 < S[xstar] ∧ 0 < I[xstar] ∧ 0 < L[xstar] := by
  have hβ : 0 < p.β := by
    by_contra hβ0
    have hβ_eq : p.β = 0 := le_antisymm (not_lt.1 hβ0) hp.β_nonneg
    have hR0 : R0 p = 0 := by
      rw [R0, RE, RI, RL, hρ, hβ_eq]
      simp
    linarith
  have hfI : field p xstar (Sum.inl (Sum.inr 0)) = 0 := congrFun hf _
  have hfL : field p xstar (Sum.inl (Sum.inr 1)) = 0 := congrFun hf _
  have hfS : field p xstar (Sum.inr 0) = 0 := congrFun hf _
  dsimp only [field, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    at hfI hfL hfS
  have hI : 0 < I[xstar] := by
    have h1 : (p.δ₁ + p.μ) * I[xstar] = p.α * p.γ * E[xstar] := by linarith
    have h2 : 0 < p.α * p.γ * E[xstar] := mul_pos (mul_pos hp.α_pos hγ₀) hE
    have h3 : 0 < p.δ₁ + p.μ := by have := hp.δ₁_nonneg; have := hp.μ_pos; positivity
    exact pos_of_mul_pos_right (h1 ▸ h2) h3.le
  have hL : 0 < L[xstar] := by
    have h1 : (p.δ₂ + p.μ) * L[xstar] = p.α * (1 - p.γ) * E[xstar] := by linarith
    have h2 : 0 < p.α * (1 - p.γ) * E[xstar] :=
      mul_pos (mul_pos hp.α_pos (sub_pos.2 hγ₁)) hE
    have h3 : 0 < p.δ₂ + p.μ := by have := hp.δ₂_nonneg; have := hp.μ_pos; positivity
    exact pos_of_mul_pos_right (h1 ▸ h2) h3.le
  have hS : 0 < S[xstar] := by
    by_contra hS0
    have hS_eq : S[xstar] = 0 := le_antisymm (not_lt.1 hS0) (hxstar.1 (Sum.inr 0))
    rw [hS_eq, hρ] at hfS
    have hV_nn : 0 ≤ p.ω * V[xstar] := mul_nonneg hp.ω_nonneg (hxstar.1 (Sum.inr 1))
    linarith [hp.μ_pos]
  exact ⟨hβ, hS, hI, hL⟩

private theorem endemic_V_pos {p : Params} (hp : p.IsAdmissible) (hε : 0 < p.ε)
    {xstar : State} (hxstar : xstar ∈ feasible) (hf : field p xstar = 0)
    (hS : 0 < S[xstar]) : 0 < V[xstar] := by
  have hfV : field p xstar (Sum.inr 1) = 0 := congrFun hf _
  simp only [field, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at hfV
  by_contra hV0
  have hV_eq : V[xstar] = 0 := le_antisymm (not_lt.1 hV0) (hxstar.1 (Sum.inr 1))
  rw [hV_eq] at hfV
  have hε₁_nn : 0 ≤ p.ε₁ * E[xstar] := mul_nonneg hp.ε₁_nonneg (hxstar.1 (Sum.inl (Sum.inl 0)))
  linarith [mul_pos hε hS]

private noncomputable def endemicCI (p : Params) (xstar : State) : ℝ :=
  p.β * (S[xstar] + p.κ * V[xstar]) / (p.δ₁ + p.μ)

private noncomputable def endemicCL (p : Params) (xstar : State) : ℝ :=
  p.β * (S[xstar] + p.κ * V[xstar]) / (p.δ₂ + p.μ)

private noncomputable def endemicLyapunov (p : Params) (xstar x : State) : ℝ :=
  volterra S[xstar] S[x] + volterra V[xstar] V[x] + volterra E[xstar] E[x] +
    endemicCI p xstar * volterra I[xstar] I[x] + endemicCL p xstar * volterra L[xstar] L[x]

private noncomputable def endemicLyapunovDeriv (p : Params) (xstar x : State) : ℝ :=
  let s := S[x] / S[xstar]
  let v := V[x] / V[xstar]
  let e := E[x] / E[xstar]
  let i := I[x] / I[xstar]
  let l := L[x] / L[xstar];
  -p.μ * S[xstar] * (s - 1) ^ 2 / s +
    p.μ * V[xstar] * (3 - 1 / s - v - s / v) +
    p.ω * V[xstar] * (2 - v / s - s / v) +
    p.β * S[xstar] * I[xstar] * (3 - 1 / s - s * i / e - e / i) +
    p.β * S[xstar] * L[xstar] * (3 - 1 / s - s * l / e - e / l) +
    p.κ * p.β * V[xstar] * I[xstar] * (4 - 1 / s - s / v - v * i / e - e / i) +
    p.κ * p.β * V[xstar] * L[xstar] * (4 - 1 / s - s / v - v * l / e - e / l)

private theorem endemicLyapunov_continuousAt {p : Params} {xstar x : State}
    (hS : 0 < S[x]) (hV : 0 < V[x]) (hE : 0 < E[x]) (hI : 0 < I[x]) (hL : 0 < L[x])
    (hSs : 0 < S[xstar]) (hVs : 0 < V[xstar]) (hEs : 0 < E[xstar])
    (hIs : 0 < I[xstar]) (hLs : 0 < L[xstar]) :
    ContinuousAt (endemicLyapunov p xstar) x := by
  have hvc : ∀ {a y : ℝ}, 0 < a → 0 < y → ContinuousAt (volterra a) y := fun ha hy =>
    (hasDerivAt_volterra ha.ne' hy.ne').continuousAt
  unfold endemicLyapunov
  refine (((((hvc hSs hS).comp (f := fun y : State => S[y])
    (continuous_apply (Sum.inr 0)).continuousAt).add
    ((hvc hVs hV).comp (f := fun y : State => V[y])
      (continuous_apply (Sum.inr 1)).continuousAt)).add
    ((hvc hEs hE).comp (f := fun y : State => E[y])
      (continuous_apply (Sum.inl (Sum.inl 0))).continuousAt)).add
    (((hvc hIs hI).comp (f := fun y : State => I[y])
      (continuous_apply (Sum.inl (Sum.inr 0))).continuousAt).const_mul _)).add
    (((hvc hLs hL).comp (f := fun y : State => L[y])
      (continuous_apply (Sum.inl (Sum.inr 1))).continuousAt).const_mul _)

private theorem endemicLyapunov_deriv_eq {p : Params} (hp : p.IsAdmissible)
    (hρ : p.ρ = 0) (hε₁ : p.ε₁ = 0)
    {xstar x : State} (hf : field p xstar = 0)
    (hSs : S[xstar] ≠ 0) (hVs : V[xstar] ≠ 0) (hEs : E[xstar] ≠ 0)
    (hIs : I[xstar] ≠ 0) (hLs : L[xstar] ≠ 0)
    (hS : S[x] ≠ 0) (hV : V[x] ≠ 0) (hE : E[x] ≠ 0) (hI : I[x] ≠ 0) (hL : L[x] ≠ 0) :
    (1 - S[xstar] / S[x]) * field p x (Sum.inr 0) +
      (1 - V[xstar] / V[x]) * field p x (Sum.inr 1) +
      (1 - E[xstar] / E[x]) * field p x (Sum.inl (Sum.inl 0)) +
      endemicCI p xstar * (1 - I[xstar] / I[x]) * field p x (Sum.inl (Sum.inr 0)) +
      endemicCL p xstar * (1 - L[xstar] / L[x]) * field p x (Sum.inl (Sum.inr 1)) =
      endemicLyapunovDeriv p xstar x := by
  have hfE : field p xstar (Sum.inl (Sum.inl 0)) = 0 := congrFun hf _
  have hfI : field p xstar (Sum.inl (Sum.inr 0)) = 0 := congrFun hf _
  have hfL : field p xstar (Sum.inl (Sum.inr 1)) = 0 := congrFun hf _
  have hfS : field p xstar (Sum.inr 0) = 0 := congrFun hf _
  have hfV : field p xstar (Sum.inr 1) = 0 := congrFun hf _
  dsimp only [field, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    at hfE hfI hfL hfS hfV
  rw [hρ, hε₁] at hfE
  rw [hρ] at hfS
  rw [hε₁] at hfV
  have h1 : p.δ₁ + p.μ ≠ 0 := by have := hp.δ₁_nonneg; have := hp.μ_pos; positivity
  have h2 : p.δ₂ + p.μ ≠ 0 := by have := hp.δ₂_nonneg; have := hp.μ_pos; positivity
  have hμ_eq : p.μ = (p.ε + p.μ) * S[xstar] + p.β * S[xstar] * (I[xstar] + L[xstar]) -
      p.ω * V[xstar] := by linarith
  have hεS_eq : p.ε * S[xstar] =
      (p.ω + p.μ) * V[xstar] + p.κ * p.β * V[xstar] * (I[xstar] + L[xstar]) := by linarith
  have hαE_eq : (p.α + p.μ) * E[xstar] =
      p.β * (S[xstar] + p.κ * V[xstar]) * (I[xstar] + L[xstar]) := by linarith
  have hI_eq : p.α * p.γ * E[xstar] = (p.δ₁ + p.μ) * I[xstar] := by linarith
  have hL_eq : p.α * (1 - p.γ) * E[xstar] = (p.δ₂ + p.μ) * L[xstar] := by linarith
  have hS_f : field p x (Sum.inr 0) = p.μ * (S[xstar] - S[x]) +
      ((p.ω + p.μ) * V[xstar] + p.κ * p.β * V[xstar] * (I[xstar] + L[xstar])) *
        (1 - S[x] / S[xstar]) +
      p.ω * (V[x] - V[xstar]) + p.β * S[xstar] * (I[xstar] + L[xstar]) -
      p.β * S[x] * (I[x] + L[x]) := by
    simp only [field, Sum.elim_inr, Matrix.cons_val_zero]
    have h1_eq : p.ε * S[xstar] * (1 - S[x] / S[xstar]) = p.ε * (S[xstar] - S[x]) := by
      field_simp
    rw [hρ, ← hεS_eq, h1_eq]; linarith
  have hV_f : field p x (Sum.inr 1) =
      ((p.ω + p.μ) * V[xstar] + p.κ * p.β * V[xstar] * (I[xstar] + L[xstar])) *
        (S[x] / S[xstar]) -
      (p.ω + p.μ) * V[x] - p.κ * p.β * V[x] * (I[x] + L[x]) := by
    simp only [field, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1_eq : p.ε * S[xstar] * (S[x] / S[xstar]) = p.ε * S[x] := by field_simp
    rw [hε₁, ← h1_eq, hεS_eq]; ring
  have hE_f : field p x (Sum.inl (Sum.inl 0)) =
      p.β * S[x] * (I[x] + L[x]) + p.κ * p.β * V[x] * (I[x] + L[x]) -
      (p.β * (S[xstar] + p.κ * V[xstar]) * (I[xstar] + L[xstar])) * (E[x] / E[xstar]) := by
    simp only [field, Sum.elim_inl, Matrix.cons_val_zero]
    have h1_eq : (p.α + p.μ) * E[xstar] * (E[x] / E[xstar]) = (p.α + p.μ) * E[x] := by field_simp
    rw [hρ, hε₁, add_zero, ← h1_eq, hαE_eq]; ring
  have hI_f : field p x (Sum.inl (Sum.inr 0)) =
      (p.δ₁ + p.μ) * I[xstar] * (E[x] / E[xstar] - I[x] / I[xstar]) := by
    simp only [field, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
    have h1_eq : p.α * p.γ * E[xstar] * (E[x] / E[xstar]) = p.α * p.γ * E[x] := by field_simp
    have h2_eq : (p.δ₁ + p.μ) * I[xstar] * (I[x] / I[xstar]) = (p.δ₁ + p.μ) * I[x] := by
      field_simp
    rw [← h1_eq, ← h2_eq, hI_eq]; ring
  have hL_f : field p x (Sum.inl (Sum.inr 1)) =
      (p.δ₂ + p.μ) * L[xstar] * (E[x] / E[xstar] - L[x] / L[xstar]) := by
    simp only [field, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1_eq : p.α * (1 - p.γ) * E[xstar] * (E[x] / E[xstar]) =
        p.α * (1 - p.γ) * E[x] := by field_simp
    have h2_eq : (p.δ₂ + p.μ) * L[xstar] * (L[x] / L[xstar]) = (p.δ₂ + p.μ) * L[x] := by
      field_simp
    rw [← h1_eq, ← h2_eq, hL_eq]; ring
  rw [hS_f, hV_f, hE_f, hI_f, hL_f]
  dsimp only [endemicLyapunovDeriv, endemicCI, endemicCL]
  field_simp
  ring

private theorem endemicLyapunovDeriv_nonpos {p : Params} (hp : p.IsAdmissible)
    {xstar x : State}
    (hSs : 0 < S[xstar]) (hVs : 0 < V[xstar]) (hEs : 0 < E[xstar])
    (hIs : 0 < I[xstar]) (hLs : 0 < L[xstar])
    (hS : 0 < S[x]) (hV : 0 < V[x]) (hE : 0 < E[x]) (hI : 0 < I[x]) (hL : 0 < L[x]) :
    endemicLyapunovDeriv p xstar x ≤ 0 := by
  dsimp only [endemicLyapunovDeriv]
  set s := S[x] / S[xstar]; set v := V[x] / V[xstar]
  set e := E[x] / E[xstar]; set i := I[x] / I[xstar]; set l := L[x] / L[xstar]
  have hs : 0 < s := div_pos hS hSs
  have hv : 0 < v := div_pos hV hVs
  have he : 0 < e := div_pos hE hEs
  have hi : 0 < i := div_pos hI hIs
  have hl : 0 < l := div_pos hL hLs
  have ht1 : -p.μ * S[xstar] * (s - 1) ^ 2 / s ≤ 0 := by
    have h0 : 0 ≤ p.μ * S[xstar] * (s - 1) ^ 2 / s :=
      div_nonneg (mul_nonneg (mul_nonneg hp.μ_pos.le hSs.le) (sq_nonneg _)) hs.le
    simpa [neg_div, neg_mul] using neg_nonpos.2 h0
  have ht2 : p.μ * V[xstar] * (3 - 1 / s - v - s / v) ≤ 0 := by
    have h3 := three_le_add_of_mul_eq_one (one_div_pos.2 hs) hv (div_pos hs hv)
      (by field_simp)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp.μ_pos.le hVs.le) (by linarith)
  have ht3 : p.ω * V[xstar] * (2 - v / s - s / v) ≤ 0 := by
    have h2 := two_le_add_inv (div_pos hv hs)
    have hinv : (v / s)⁻¹ = s / v := inv_div v s
    rw [hinv] at h2
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp.ω_nonneg hVs.le) (by linarith)
  have ht4 : p.β * S[xstar] * I[xstar] * (3 - 1 / s - s * i / e - e / i) ≤ 0 := by
    have h3 := three_le_add_of_mul_eq_one (one_div_pos.2 hs)
      (div_pos (mul_pos hs hi) he) (div_pos he hi) (by field_simp)
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg hp.β_nonneg hSs.le) hIs.le) (by linarith)
  have ht5 : p.β * S[xstar] * L[xstar] * (3 - 1 / s - s * l / e - e / l) ≤ 0 := by
    have h3 := three_le_add_of_mul_eq_one (one_div_pos.2 hs)
      (div_pos (mul_pos hs hl) he) (div_pos he hl) (by field_simp)
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg hp.β_nonneg hSs.le) hLs.le) (by linarith)
  have ht6 : p.κ * p.β * V[xstar] * I[xstar] * (4 - 1 / s - s / v - v * i / e - e / i) ≤ 0 := by
    have h4 := four_le_add_of_mul_eq_one (one_div_pos.2 hs) (div_pos hs hv)
      (div_pos (mul_pos hv hi) he) (div_pos he hi) (by field_simp)
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (mul_nonneg hp.κ_nonneg hp.β_nonneg) hVs.le) hIs.le) (by linarith)
  have ht7 : p.κ * p.β * V[xstar] * L[xstar] * (4 - 1 / s - s / v - v * l / e - e / l) ≤ 0 := by
    have h4 := four_le_add_of_mul_eq_one (one_div_pos.2 hs) (div_pos hs hv)
      (div_pos (mul_pos hv hl) he) (div_pos he hl) (by field_simp)
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (mul_nonneg hp.κ_nonneg hp.β_nonneg) hVs.le) hLs.le) (by linarith)
  linarith

private theorem endemicLyapunovDeriv_eq_zero {p : Params} (hp : p.IsAdmissible) (hβ : 0 < p.β)
    {xstar x : State}
    (hSs : 0 < S[xstar]) (hVs : 0 < V[xstar]) (hEs : 0 < E[xstar])
    (hIs : 0 < I[xstar]) (hLs : 0 < L[xstar])
    (hS : 0 < S[x]) (hV : 0 < V[x]) (hE : 0 < E[x]) (hI : 0 < I[x]) (hL : 0 < L[x])
    (h0 : endemicLyapunovDeriv p xstar x = 0) :
    S[x] = S[xstar] ∧ V[x] = V[xstar] ∧
      I[x] / I[xstar] = E[x] / E[xstar] ∧ L[x] / L[xstar] = E[x] / E[xstar] := by
  dsimp only [endemicLyapunovDeriv] at h0
  set s := S[x] / S[xstar]; set v := V[x] / V[xstar]
  set e := E[x] / E[xstar]; set i := I[x] / I[xstar]; set l := L[x] / L[xstar]
  have hs : 0 < s := div_pos hS hSs
  have hv : 0 < v := div_pos hV hVs
  have he : 0 < e := div_pos hE hEs
  have hi : 0 < i := div_pos hI hIs
  have hl : 0 < l := div_pos hL hLs
  have ht1 : -p.μ * S[xstar] * (s - 1) ^ 2 / s ≤ 0 := by
    have h0 : 0 ≤ p.μ * S[xstar] * (s - 1) ^ 2 / s :=
      div_nonneg (mul_nonneg (mul_nonneg hp.μ_pos.le hSs.le) (sq_nonneg _)) hs.le
    simpa [neg_div, neg_mul] using neg_nonpos.2 h0
  have ht2 : p.μ * V[xstar] * (3 - 1 / s - v - s / v) ≤ 0 := by
    have h3 := three_le_add_of_mul_eq_one (one_div_pos.2 hs) hv (div_pos hs hv) (by field_simp)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp.μ_pos.le hVs.le) (by linarith)
  have ht3 : p.ω * V[xstar] * (2 - v / s - s / v) ≤ 0 := by
    have h2 := two_le_add_inv (div_pos hv hs)
    rw [inv_div] at h2
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp.ω_nonneg hVs.le) (by linarith)
  have ht4 : p.β * S[xstar] * I[xstar] * (3 - 1 / s - s * i / e - e / i) ≤ 0 := by
    have h3 := three_le_add_of_mul_eq_one (one_div_pos.2 hs)
      (div_pos (mul_pos hs hi) he) (div_pos he hi) (by field_simp)
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg hp.β_nonneg hSs.le) hIs.le) (by linarith)
  have ht5 : p.β * S[xstar] * L[xstar] * (3 - 1 / s - s * l / e - e / l) ≤ 0 := by
    have h3 := three_le_add_of_mul_eq_one (one_div_pos.2 hs)
      (div_pos (mul_pos hs hl) he) (div_pos he hl) (by field_simp)
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg hp.β_nonneg hSs.le) hLs.le) (by linarith)
  have ht6 : p.κ * p.β * V[xstar] * I[xstar] * (4 - 1 / s - s / v - v * i / e - e / i) ≤ 0 := by
    have h4 := four_le_add_of_mul_eq_one (one_div_pos.2 hs) (div_pos hs hv)
      (div_pos (mul_pos hv hi) he) (div_pos he hi) (by field_simp)
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (mul_nonneg hp.κ_nonneg hp.β_nonneg) hVs.le) hIs.le) (by linarith)
  have ht7 : p.κ * p.β * V[xstar] * L[xstar] * (4 - 1 / s - s / v - v * l / e - e / l) ≤ 0 := by
    have h4 := four_le_add_of_mul_eq_one (one_div_pos.2 hs) (div_pos hs hv)
      (div_pos (mul_pos hv hl) he) (div_pos he hl) (by field_simp)
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (mul_nonneg hp.κ_nonneg hp.β_nonneg) hVs.le) hLs.le) (by linarith)
  have h10 : -p.μ * S[xstar] * (s - 1) ^ 2 / s = 0 := by linarith
  have h20 : p.μ * V[xstar] * (3 - 1 / s - v - s / v) = 0 := by linarith
  have h40 : p.β * S[xstar] * I[xstar] * (3 - 1 / s - s * i / e - e / i) = 0 := by linarith
  have h50 : p.β * S[xstar] * L[xstar] * (3 - 1 / s - s * l / e - e / l) = 0 := by linarith
  have hs1 : s = 1 := by
    have hne : -p.μ * S[xstar] ≠ 0 := by nlinarith [hp.μ_pos]
    have hsq : (s - 1) ^ 2 = 0 := by
      have := (div_eq_zero_iff.1 h10).resolve_right hs.ne'
      exact (mul_eq_zero.1 this).resolve_left hne
    linarith [sq_eq_zero_iff.1 hsq]
  have hv1 : v = 1 := by
    have h3 : 1 / s + v + s / v = 3 := by
      have := (mul_eq_zero.1 h20).resolve_left (mul_pos hp.μ_pos hVs).ne'
      linarith
    exact (eq_one_of_add_eq_three (one_div_pos.2 hs) hv (div_pos hs hv)
      (by field_simp) h3).2.1
  have hie : i = e := by
    have h3 : 1 / s + s * i / e + e / i = 3 := by
      have := (mul_eq_zero.1 h40).resolve_left (mul_pos (mul_pos hβ hSs) hIs).ne'
      linarith
    have heq := (eq_one_of_add_eq_three (one_div_pos.2 hs) (div_pos (mul_pos hs hi) he)
      (div_pos he hi) (by field_simp) h3).2.2
    exact (div_eq_one_iff_eq hi.ne').1 heq |>.symm
  have hle : l = e := by
    have h3 : 1 / s + s * l / e + e / l = 3 := by
      have := (mul_eq_zero.1 h50).resolve_left (mul_pos (mul_pos hβ hSs) hLs).ne'
      linarith
    have heq := (eq_one_of_add_eq_three (one_div_pos.2 hs) (div_pos (mul_pos hs hl) he)
      (div_pos he hl) (by field_simp) h3).2.2
    exact (div_eq_one_iff_eq hl.ne').1 heq |>.symm
  exact ⟨(div_eq_one_iff_eq hSs.ne').1 hs1, (div_eq_one_iff_eq hVs.ne').1 hv1, hie, hle⟩

private theorem hasDerivAt_endemicLyapunov {p : Params} (hp : p.IsAdmissible)
    (hρ : p.ρ = 0) (hε₁ : p.ε₁ = 0) {xstar : State} (hf : field p xstar = 0)
    (hSs : 0 < S[xstar]) (hVs : 0 < V[xstar]) (hEs : 0 < E[xstar])
    (hIs : 0 < I[xstar]) (hLs : 0 < L[xstar])
    {x : ℝ → State} {t : ℝ} (hx : HasDerivAt x (field p (x t)) t)
    (hS : 0 < S[x t]) (hV : 0 < V[x t]) (hE : 0 < E[x t]) (hI : 0 < I[x t]) (hL : 0 < L[x t]) :
    HasDerivAt (fun r => endemicLyapunov p xstar (x r))
      (endemicLyapunovDeriv p xstar (x t)) t := by
  have hd : ∀ i, HasDerivAt (fun r => x r i) (field p (x t) i) t := fun i =>
    hasDerivAt_pi.1 hx i
  have hvS := (hasDerivAt_volterra hSs.ne' hS.ne').comp t (hd (Sum.inr 0))
  have hvV := (hasDerivAt_volterra hVs.ne' hV.ne').comp t (hd (Sum.inr 1))
  have hvE := (hasDerivAt_volterra hEs.ne' hE.ne').comp t (hd (Sum.inl (Sum.inl 0)))
  have hvI := ((hasDerivAt_volterra hIs.ne' hI.ne').comp t
    (hd (Sum.inl (Sum.inr 0)))).const_mul (endemicCI p xstar)
  have hvL := ((hasDerivAt_volterra hLs.ne' hL.ne').comp t
    (hd (Sum.inl (Sum.inr 1)))).const_mul (endemicCL p xstar)
  have hsum := (((hvS.add hvV).add hvE).add hvI).add hvL
  refine hsum.congr_deriv ?_
  have heq := endemicLyapunov_deriv_eq hp hρ hε₁ hf hSs.ne' hVs.ne' hEs.ne' hIs.ne' hLs.ne'
    hS.ne' hV.ne' hE.ne' hI.ne' hL.ne'
  linarith [heq]

private theorem pos_of_pos_at {p : Params} (hp : p.IsAdmissible) (hρ : p.ρ = 0)
    {x : ℝ → State} {a : ℝ} (hx : ∀ t, a ≤ t → HasDerivAt x (field p (x t)) t)
    (hxK : ∀ t, a ≤ t → x t ∈ feasible)
    (hS0 : 0 < S[x a]) (hV0 : 0 < V[x a]) (hE0 : 0 < E[x a])
    (hI0 : 0 < I[x a]) (hL0 : 0 < L[x a])
    {t : ℝ} (ht : a ≤ t) :
    0 < S[x t] ∧ 0 < V[x t] ∧ 0 < E[x t] ∧ 0 < I[x t] ∧ 0 < L[x t] := by
  have hS : 0 < S[x t] := pos_of_ge_neg_mul hS0 (k := p.β + p.ε + p.μ)
    (fun s hs => hasDerivAt_pi.1 (hx s hs) (Sum.inr 0)) (fun s hs => by
    have hxs := hxK s hs
    have hIL1 : I[x s] + L[x s] ≤ 1 := by
      have hsum : ∑ i, x s i = E[x s] + I[x s] + L[x s] + S[x s] + V[x s] := by
        simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]; ring
      linarith [hxs.2, hxs.1 (Sum.inl (Sum.inl 0)), hxs.1 (Sum.inr 0), hxs.1 (Sum.inr 1)]
    have hβS : p.β * S[x s] * (I[x s] + L[x s]) ≤ p.β * S[x s] := by
      simpa using mul_le_mul_of_nonneg_left hIL1 (mul_nonneg hp.β_nonneg (hxs.1 (Sum.inr 0)))
    have hωV : 0 ≤ p.ω * V[x s] := mul_nonneg hp.ω_nonneg (hxs.1 (Sum.inr 1))
    dsimp only [field, Sum.elim_inr, Matrix.cons_val_zero]
    rw [hρ]; linarith [hp.μ_pos]) ht
  have hV : 0 < V[x t] := pos_of_ge_neg_mul hV0 (k := p.ω + p.κ * p.β + p.μ)
    (fun s hs => hasDerivAt_pi.1 (hx s hs) (Sum.inr 1)) (fun s hs => by
    have hxs := hxK s hs
    have hIL1 : I[x s] + L[x s] ≤ 1 := by
      have hsum : ∑ i, x s i = E[x s] + I[x s] + L[x s] + S[x s] + V[x s] := by
        simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]; ring
      linarith [hxs.2, hxs.1 (Sum.inl (Sum.inl 0)), hxs.1 (Sum.inr 0), hxs.1 (Sum.inr 1)]
    have hκβV : p.κ * p.β * V[x s] * (I[x s] + L[x s]) ≤ p.κ * p.β * V[x s] := by
      simpa using mul_le_mul_of_nonneg_left hIL1
        (mul_nonneg (mul_nonneg hp.κ_nonneg hp.β_nonneg) (hxs.1 (Sum.inr 1)))
    have hεS : 0 ≤ p.ε * S[x s] := mul_nonneg hp.ε_nonneg (hxs.1 (Sum.inr 0))
    have hε₁E : 0 ≤ p.ε₁ * E[x s] := mul_nonneg hp.ε₁_nonneg (hxs.1 (Sum.inl (Sum.inl 0)))
    simp only [field, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith) ht
  have hE : 0 < E[x t] := pos_of_ge_neg_mul hE0 (k := p.α + p.ε₁ + p.μ)
    (fun s hs => hasDerivAt_pi.1 (hx s hs) (Sum.inl (Sum.inl 0))) (fun s hs => by
    have hxs := hxK s hs
    have hIL_nn : 0 ≤ I[x s] + L[x s] :=
      add_nonneg (hxs.1 (Sum.inl (Sum.inr 0))) (hxs.1 (Sum.inl (Sum.inr 1)))
    have h1 : 0 ≤ p.β * S[x s] * (I[x s] + L[x s]) :=
      mul_nonneg (mul_nonneg hp.β_nonneg (hxs.1 (Sum.inr 0))) hIL_nn
    have h2 : 0 ≤ p.κ * p.β * V[x s] * (I[x s] + L[x s]) :=
      mul_nonneg (mul_nonneg (mul_nonneg hp.κ_nonneg hp.β_nonneg) (hxs.1 (Sum.inr 1))) hIL_nn
    have h3 : 0 ≤ p.ρ * p.μ * E[x s] :=
      mul_nonneg (mul_nonneg hp.ρ_nonneg hp.μ_pos.le) (hxs.1 (Sum.inl (Sum.inl 0)))
    dsimp only [field, Sum.elim_inl, Matrix.cons_val_zero]
    linarith) ht
  have hI : 0 < I[x t] := pos_of_ge_neg_mul hI0 (k := p.δ₁ + p.μ)
    (fun s hs => hasDerivAt_pi.1 (hx s hs) (Sum.inl (Sum.inr 0))) (fun s hs => by
    have h1 : 0 ≤ p.α * p.γ * E[x s] :=
      mul_nonneg (mul_nonneg hp.α_pos.le hp.γ_nonneg) ((hxK s hs).1 (Sum.inl (Sum.inl 0)))
    dsimp only [field, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
    linarith) ht
  have hL : 0 < L[x t] := pos_of_ge_neg_mul hL0 (k := p.δ₂ + p.μ)
    (fun s hs => hasDerivAt_pi.1 (hx s hs) (Sum.inl (Sum.inr 1))) (fun s hs => by
    have h1 : 0 ≤ p.α * (1 - p.γ) * E[x s] :=
      mul_nonneg (mul_nonneg hp.α_pos.le (sub_nonneg.2 hp.γ_le_one))
        ((hxK s hs).1 (Sum.inl (Sum.inl 0)))
    simp only [field, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith) ht
  exact ⟨hS, hV, hE, hI, hL⟩

private theorem endemic_lyapunov_antitone {p : Params} (hp : p.IsAdmissible)
    (hρ : p.ρ = 0) (hε₁ : p.ε₁ = 0) {xstar : State} (hf : field p xstar = 0)
    (hSs : 0 < S[xstar]) (hVs : 0 < V[xstar]) (hEs : 0 < E[xstar])
    (hIs : 0 < I[xstar]) (hLs : 0 < L[xstar])
    {x : ℝ → State} {a : ℝ} (hx : ∀ t, a ≤ t → HasDerivAt x (field p (x t)) t)
    (hxK : ∀ t, a ≤ t → x t ∈ feasible)
    (hS0 : 0 < S[x a]) (hV0 : 0 < V[x a]) (hE0 : 0 < E[x a])
    (hI0 : 0 < I[x a]) (hL0 : 0 < L[x a]) :
    AntitoneOn (fun t => endemicLyapunov p xstar (x t)) (Ici a) := by
  have hpos : ∀ t, a ≤ t → 0 < S[x t] ∧ 0 < V[x t] ∧ 0 < E[x t] ∧ 0 < I[x t] ∧ 0 < L[x t] :=
    fun t ht => pos_of_pos_at hp hρ hx hxK hS0 hV0 hE0 hI0 hL0 ht
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun t => endemicLyapunovDeriv p xstar (x t)) (convex_Ici a) ?_ ?_ ?_
  · intro t ht
    obtain ⟨hS, hV, hE, hI, hL⟩ := hpos t ht
    exact (hasDerivAt_endemicLyapunov hp hρ hε₁ hf hSs hVs hEs hIs hLs
      (hx t ht) hS hV hE hI hL).continuousAt.continuousWithinAt
  · intro t ht
    have hta : a ≤ t := (interior_subset ht)
    obtain ⟨hS, hV, hE, hI, hL⟩ := hpos t hta
    exact (hasDerivAt_endemicLyapunov hp hρ hε₁ hf hSs hVs hEs hIs hLs
      (hx t hta) hS hV hE hI hL).hasDerivWithinAt
  · intro t ht
    have hta : a ≤ t := (interior_subset ht)
    obtain ⟨hS, hV, hE, hI, hL⟩ := hpos t hta
    exact endemicLyapunovDeriv_nonpos hp hSs hVs hEs hIs hLs hS hV hE hI hL

private theorem endemic_pos_at_one {p : Params} (hp : p.IsAdmissible) (hρ : p.ρ = 0)
    (hε : 0 < p.ε) (hγ₀ : 0 < p.γ) (hγ₁ : p.γ < 1) (hβ : 0 < p.β)
    {x : ℝ → State} (hx : IsSolution p x) (hx0 : x 0 ∈ feasible)
    (hEIL : 0 < E[x 0] + I[x 0] + L[x 0]) :
    0 < S[x 1] ∧ 0 < V[x 1] ∧ 0 < E[x 1] ∧ 0 < I[x 1] ∧ 0 < L[x 1] := by
  have hxK : ∀ t, 0 ≤ t → x t ∈ feasible := fun t ht => hx.mem_feasible hp hx0 ht
  have hS_pos : ∀ {t : ℝ}, 0 < t → 0 < S[x t] := fun {t} ht => by
    refine pos_of_ge_const_sub hp.μ_pos (hx0.1 (Sum.inr 0)) ht (k := p.β + p.ε + p.μ)
      (fun s hs => hasDerivAt_pi.1 (hx s hs.1) (Sum.inr 0)) (fun s hs => ?_)
    have hxs := hxK s hs.1
    have hIL1 : I[x s] + L[x s] ≤ 1 := by
      have hsum : ∑ i, x s i = E[x s] + I[x s] + L[x s] + S[x s] + V[x s] := by
        simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]; ring
      linarith [hxs.2, hxs.1 (Sum.inl (Sum.inl 0)), hxs.1 (Sum.inr 0), hxs.1 (Sum.inr 1)]
    have hβS : p.β * S[x s] * (I[x s] + L[x s]) ≤ p.β * S[x s] := by
      simpa using mul_le_mul_of_nonneg_left hIL1 (mul_nonneg hp.β_nonneg (hxs.1 (Sum.inr 0)))
    have hωV : 0 ≤ p.ω * V[x s] := mul_nonneg hp.ω_nonneg (hxs.1 (Sum.inr 1))
    dsimp only [field, Sum.elim_inr, Matrix.cons_val_zero]
    rw [hρ]; linarith
  have hS14 : 0 < S[x (1 / 4)] := hS_pos (by norm_num)
  have hS_ge_on : ∀ s ∈ Icc (1 / 4 : ℝ) (1 / 2),
      S[x (1 / 4)] * exp (-(p.β + p.ε + p.μ) * (1 / 4)) ≤ S[x s] := fun s hs => by
    have hle := le_exp_neg_mul_of_le (u := fun r => -S[x r])
      (u' := fun r => -field p (x r) (Sum.inr 0)) (a := 1 / 4) (k := p.β + p.ε + p.μ)
      (fun r hr => (hasDerivAt_pi.1 (hx r (by linarith)) (Sum.inr 0)).neg) (fun r hr => by
        have hxr := hxK r (by linarith)
        have hIL1 : I[x r] + L[x r] ≤ 1 := by
          have hsum : ∑ i, x r i = E[x r] + I[x r] + L[x r] + S[x r] + V[x r] := by
            simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]; ring
          linarith [hxr.2, hxr.1 (Sum.inl (Sum.inl 0)), hxr.1 (Sum.inr 0), hxr.1 (Sum.inr 1)]
        have hβS : p.β * S[x r] * (I[x r] + L[x r]) ≤ p.β * S[x r] := by
          simpa using mul_le_mul_of_nonneg_left hIL1 (mul_nonneg hp.β_nonneg (hxr.1 (Sum.inr 0)))
        have hωV : 0 ≤ p.ω * V[x r] := mul_nonneg hp.ω_nonneg (hxr.1 (Sum.inr 1))
        dsimp only [field, Sum.elim_inr, Matrix.cons_val_zero]
        rw [hρ]; linarith [hp.μ_pos]) hs.1
    have hexp : exp (-(p.β + p.ε + p.μ) * (1 / 4)) ≤ exp (-(p.β + p.ε + p.μ) * (s - 1 / 4)) := by
      apply exp_le_exp.2
      have h1 : s - 1 / 4 ≤ 1 / 4 := by linarith [hs.2]
      have h2 : 0 ≤ p.β + p.ε + p.μ := by
        have := hp.β_nonneg; have := hp.ε_nonneg; have := hp.μ_pos; positivity
      nlinarith
    nlinarith
  set mS : ℝ := S[x (1 / 4)] * exp (-(p.β + p.ε + p.μ) * (1 / 4))
  have hmS : 0 < mS := mul_pos hS14 (exp_pos _)
  have hV12 : 0 < V[x (1 / 2)] := by
    refine pos_of_ge_const_sub (mul_pos hε hmS) ((hxK (1 / 4) (by norm_num)).1 (Sum.inr 1))
      (by norm_num : (1 / 4 : ℝ) < 1 / 2) (k := p.ω + p.κ * p.β + p.μ)
      (fun s hs => hasDerivAt_pi.1 (hx s (by linarith [hs.1])) (Sum.inr 1)) (fun s hs => ?_)
    have hxs := hxK s (by linarith [hs.1])
    have hIL1 : I[x s] + L[x s] ≤ 1 := by
      have hsum : ∑ i, x s i = E[x s] + I[x s] + L[x s] + S[x s] + V[x s] := by
        simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]; ring
      linarith [hxs.2, hxs.1 (Sum.inl (Sum.inl 0)), hxs.1 (Sum.inr 0), hxs.1 (Sum.inr 1)]
    have hκβV : p.κ * p.β * V[x s] * (I[x s] + L[x s]) ≤ p.κ * p.β * V[x s] := by
      simpa using mul_le_mul_of_nonneg_left hIL1
        (mul_nonneg (mul_nonneg hp.κ_nonneg hp.β_nonneg) (hxs.1 (Sum.inr 1)))
    have hεS : p.ε * mS ≤ p.ε * S[x s] := mul_le_mul_of_nonneg_left (hS_ge_on s hs) hε.le
    have hε₁E : 0 ≤ p.ε₁ * E[x s] := mul_nonneg hp.ε₁_nonneg (hxs.1 (Sum.inl (Sum.inl 0)))
    simp only [field, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hV1 : 0 < V[x 1] := pos_of_ge_neg_mul hV12 (k := p.ω + p.κ * p.β + p.μ)
    (fun s hs => hasDerivAt_pi.1 (hx s (by linarith)) (Sum.inr 1)) (fun s hs => by
    have hxs := hxK s (by linarith)
    have hIL1 : I[x s] + L[x s] ≤ 1 := by
      have hsum : ∑ i, x s i = E[x s] + I[x s] + L[x s] + S[x s] + V[x s] := by
        simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]; ring
      linarith [hxs.2, hxs.1 (Sum.inl (Sum.inl 0)), hxs.1 (Sum.inr 0), hxs.1 (Sum.inr 1)]
    have hκβV : p.κ * p.β * V[x s] * (I[x s] + L[x s]) ≤ p.κ * p.β * V[x s] := by
      simpa using mul_le_mul_of_nonneg_left hIL1
        (mul_nonneg (mul_nonneg hp.κ_nonneg hp.β_nonneg) (hxs.1 (Sum.inr 1)))
    have hεS : 0 ≤ p.ε * S[x s] := mul_nonneg hp.ε_nonneg (hxs.1 (Sum.inr 0))
    have hε₁E : 0 ≤ p.ε₁ * E[x s] := mul_nonneg hp.ε₁_nonneg (hxs.1 (Sum.inl (Sum.inl 0)))
    simp only [field, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hE_ge_of_pos : ∀ {a : ℝ}, 0 ≤ a → 0 < E[x a] → ∀ s, a ≤ s → s ≤ 1 →
      E[x a] * exp (-(p.α + p.ε₁ + p.μ) * (1 - a)) ≤ E[x s] := by
    intro a ha hEa s has hs1
    have hle := le_exp_neg_mul_of_le (u := fun r => -E[x r])
      (u' := fun r => -field p (x r) (Sum.inl (Sum.inl 0))) (a := a) (k := p.α + p.ε₁ + p.μ)
      (fun r hr => (hasDerivAt_pi.1 (hx r (by linarith)) (Sum.inl (Sum.inl 0))).neg)
      (fun r hr => by
        have hxr := hxK r (by linarith)
        have hIL_nn : 0 ≤ I[x r] + L[x r] :=
          add_nonneg (hxr.1 (Sum.inl (Sum.inr 0))) (hxr.1 (Sum.inl (Sum.inr 1)))
        have h1 : 0 ≤ p.β * S[x r] * (I[x r] + L[x r]) :=
          mul_nonneg (mul_nonneg hp.β_nonneg (hxr.1 (Sum.inr 0))) hIL_nn
        have h2 : 0 ≤ p.κ * p.β * V[x r] * (I[x r] + L[x r]) :=
          mul_nonneg (mul_nonneg (mul_nonneg hp.κ_nonneg hp.β_nonneg) (hxr.1 (Sum.inr 1))) hIL_nn
        have h3 : 0 ≤ p.ρ * p.μ * E[x r] :=
          mul_nonneg (mul_nonneg hp.ρ_nonneg hp.μ_pos.le) (hxr.1 (Sum.inl (Sum.inl 0)))
        dsimp only [field, Sum.elim_inl, Matrix.cons_val_zero]
        linarith) has
    have hexp : exp (-(p.α + p.ε₁ + p.μ) * (1 - a)) ≤
        exp (-(p.α + p.ε₁ + p.μ) * (s - a)) := by
      apply exp_le_exp.2
      have h2 : 0 ≤ p.α + p.ε₁ + p.μ := by
        have := hp.α_pos; have := hp.ε₁_nonneg; have := hp.μ_pos; positivity
      nlinarith
    nlinarith
  have hE12 : 0 < E[x (1 / 2)] := by
    rcases lt_or_ge 0 E[x 0] with hE0 | hE0
    · have := hE_ge_of_pos le_rfl hE0 (1 / 2) (by norm_num) (by norm_num)
      exact lt_of_lt_of_le (mul_pos hE0 (exp_pos _)) this
    · have hIL0 : 0 < I[x 0] + L[x 0] := by linarith
      set kIL : ℝ := max p.δ₁ p.δ₂ + p.μ
      have hkIL : 0 ≤ kIL := by have := hp.δ₁_nonneg; have := hp.μ_pos; positivity
      have hIL_ge : ∀ s ∈ Icc (1 / 4 : ℝ) (1 / 2),
          (I[x 0] + L[x 0]) * exp (-kIL * (1 / 2)) ≤ I[x s] + L[x s] := fun s hs => by
        have hle := le_exp_neg_mul_of_le (u := fun r => -(I[x r] + L[x r]))
          (u' := fun r => -(field p (x r) (Sum.inl (Sum.inr 0)) +
            field p (x r) (Sum.inl (Sum.inr 1)))) (a := 0) (k := kIL)
          (fun r hr => ((hasDerivAt_pi.1 (hx r hr) (Sum.inl (Sum.inr 0))).add
            (hasDerivAt_pi.1 (hx r hr) (Sum.inl (Sum.inr 1)))).neg) (fun r hr => by
            have hxr := hxK r hr
            have hI_nn := hxr.1 (Sum.inl (Sum.inr 0)); have hL_nn := hxr.1 (Sum.inl (Sum.inr 1))
            have h1 : 0 ≤ p.α * p.γ * E[x r] :=
              mul_nonneg (mul_nonneg hp.α_pos.le hp.γ_nonneg) (hxr.1 (Sum.inl (Sum.inl 0)))
            have h2 : 0 ≤ p.α * (1 - p.γ) * E[x r] :=
              mul_nonneg (mul_nonneg hp.α_pos.le (sub_nonneg.2 hp.γ_le_one))
                (hxr.1 (Sum.inl (Sum.inl 0)))
            have h3 : (p.δ₁ + p.μ) * I[x r] ≤ kIL * I[x r] :=
              mul_le_mul_of_nonneg_right (by linarith [le_max_left p.δ₁ p.δ₂]) hI_nn
            have h4 : (p.δ₂ + p.μ) * L[x r] ≤ kIL * L[x r] :=
              mul_le_mul_of_nonneg_right (by linarith [le_max_right p.δ₁ p.δ₂]) hL_nn
            simp only [field, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
              Matrix.cons_val_one]
            have h_eq : -kIL * -(I[x r] + L[x r]) = kIL * I[x r] + kIL * L[x r] := by ring
            rw [h_eq]
            linarith) (t := s) (by linarith [hs.1])
        have hexp : exp (-kIL * (1 / 2)) ≤ exp (-kIL * (s - 0)) := by
          apply exp_le_exp.2; nlinarith [hs.2]
        have h1 := mul_le_mul_of_nonneg_left hexp hIL0.le
        linarith
      set mIL : ℝ := (I[x 0] + L[x 0]) * exp (-kIL * (1 / 2))
      have hmIL : 0 < mIL := mul_pos hIL0 (exp_pos _)
      refine pos_of_ge_const_sub (mul_pos (mul_pos hβ hmS) hmIL)
        ((hxK (1 / 4) (by norm_num)).1 (Sum.inl (Sum.inl 0)))
        (by norm_num : (1 / 4 : ℝ) < 1 / 2) (k := p.α + p.ε₁ + p.μ)
        (fun s hs => hasDerivAt_pi.1 (hx s (by linarith [hs.1])) (Sum.inl (Sum.inl 0)))
        (fun s hs => ?_)
      have hxs := hxK s (by linarith [hs.1])
      have hIL_nn : 0 ≤ I[x s] + L[x s] :=
        add_nonneg (hxs.1 (Sum.inl (Sum.inr 0))) (hxs.1 (Sum.inl (Sum.inr 1)))
      have hβ_ge : p.β * mS * mIL ≤ p.β * S[x s] * (I[x s] + L[x s]) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hS_ge_on s hs) hβ.le) (hIL_ge s hs) hmIL.le
          (mul_nonneg hβ.le (hxs.1 (Sum.inr 0)))
      have hκβ_nn : 0 ≤ p.κ * p.β * V[x s] * (I[x s] + L[x s]) :=
        mul_nonneg (mul_nonneg (mul_nonneg hp.κ_nonneg hβ.le) (hxs.1 (Sum.inr 1))) hIL_nn
      have hρ_nn : 0 ≤ p.ρ * p.μ * E[x s] :=
        mul_nonneg (mul_nonneg hp.ρ_nonneg hp.μ_pos.le) (hxs.1 (Sum.inl (Sum.inl 0)))
      dsimp only [field, Sum.elim_inl, Matrix.cons_val_zero]
      linarith
  set mE : ℝ := E[x (1 / 2)] * exp (-(p.α + p.ε₁ + p.μ) * (1 - 1 / 2))
  have hmE : 0 < mE := mul_pos hE12 (exp_pos _)
  have hE_on : ∀ s ∈ Icc (1 / 2 : ℝ) 1, mE ≤ E[x s] := fun s hs =>
    hE_ge_of_pos (by norm_num) hE12 s hs.1 hs.2
  have hE1 : 0 < E[x 1] := lt_of_lt_of_le hmE (hE_on 1 ⟨by norm_num, le_rfl⟩)
  have hI1 : 0 < I[x 1] := by
    refine pos_of_ge_const_sub (mul_pos (mul_pos hp.α_pos hγ₀) hmE)
      ((hxK (1 / 2) (by norm_num)).1 (Sum.inl (Sum.inr 0)))
      (by norm_num : (1 / 2 : ℝ) < 1) (k := p.δ₁ + p.μ)
      (fun s hs => hasDerivAt_pi.1 (hx s (by linarith [hs.1])) (Sum.inl (Sum.inr 0)))
      (fun s hs => ?_)
    have h1 := mul_le_mul_of_nonneg_left (hE_on s hs) (mul_nonneg hp.α_pos.le hγ₀.le)
    dsimp only [field, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
    linarith
  have hL1 : 0 < L[x 1] := by
    refine pos_of_ge_const_sub (mul_pos (mul_pos hp.α_pos (sub_pos.2 hγ₁)) hmE)
      ((hxK (1 / 2) (by norm_num)).1 (Sum.inl (Sum.inr 1)))
      (by norm_num : (1 / 2 : ℝ) < 1) (k := p.δ₂ + p.μ)
      (fun s hs => hasDerivAt_pi.1 (hx s (by linarith [hs.1])) (Sum.inl (Sum.inr 1)))
      (fun s hs => ?_)
    have h1 := mul_le_mul_of_nonneg_left (hE_on s hs) (mul_nonneg hp.α_pos.le (sub_pos.2 hγ₁).le)
    simp only [field, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  exact ⟨hS_pos one_pos, hV1, hE1, hI1, hL1⟩

private theorem endemic_tendsto {p : Params} (hp : p.IsAdmissible) (hρ : p.ρ = 0)
    (hε₁ : p.ε₁ = 0) (hε : 0 < p.ε) (hγ₀ : 0 < p.γ) (hγ₁ : p.γ < 1) (hR : 1 < R0 p)
    {xstar : State} (hxstar : xstar ∈ feasible) (hf : field p xstar = 0)
    (hE : 0 < E[xstar])
    {x : ℝ → State} (hx : IsSolution p x) (hx0 : x 0 ∈ feasible)
    (hEIL : 0 < E[x 0] + I[x 0] + L[x 0]) :
    Tendsto x atTop (𝓝 xstar) := by
  obtain ⟨hβ, hSs, hIs, hLs⟩ := endemic_pos hp hρ hγ₀ hγ₁ hR hxstar hf hE
  have hVs := endemic_V_pos hp hε hxstar hf hSs
  have hxK : ∀ t, 0 ≤ t → x t ∈ feasible := fun t ht => hx.mem_feasible hp hx0 ht
  obtain ⟨hS1, hV1, hE1, hI1, hL1⟩ := endemic_pos_at_one hp hρ hε hγ₀ hγ₁ hβ hx hx0 hEIL
  let γ : ℝ → State := fun t => x (t + 1)
  have hγ_sol : IsSolution p γ := fun t ht => by
    have h := (hx (t + 1) (by linarith)).scomp t ((hasDerivAt_id' t).add_const 1)
    exact h.congr_deriv (one_smul _ _)
  have hγ0_pos : 0 < S[γ 0] ∧ 0 < V[γ 0] ∧ 0 < E[γ 0] ∧ 0 < I[γ 0] ∧ 0 < L[γ 0] := by
    simpa [γ] using ⟨hS1, hV1, hE1, hI1, hL1⟩
  have hγ_pos : ∀ t, 0 ≤ t → 0 < S[γ t] ∧ 0 < V[γ t] ∧ 0 < E[γ t] ∧ 0 < I[γ t] ∧ 0 < L[γ t] :=
    fun t ht => pos_of_pos_at hp hρ hγ_sol (fun s hs => hxK (s + 1) (by linarith))
      hγ0_pos.1 hγ0_pos.2.1 hγ0_pos.2.2.1 hγ0_pos.2.2.2.1 hγ0_pos.2.2.2.2 ht
  have hγ_anti : AntitoneOn (fun t => endemicLyapunov p xstar (γ t)) (Ici 0) :=
    endemic_lyapunov_antitone hp hρ hε₁ hf hSs hVs hE hIs hLs hγ_sol
      (fun s hs => hxK (s + 1) (by linarith))
      hγ0_pos.1 hγ0_pos.2.1 hγ0_pos.2.2.1 hγ0_pos.2.2.2.1 hγ0_pos.2.2.2.2
  set C₀ : ℝ := endemicLyapunov p xstar (γ 0)
  have hCI_pos : 0 < endemicCI p xstar :=
    div_pos (mul_pos hβ (by linarith [mul_nonneg hp.κ_nonneg hVs.le]))
      (by have := hp.δ₁_nonneg; have := hp.μ_pos; positivity)
  have hCL_pos : 0 < endemicCL p xstar :=
    div_pos (mul_pos hβ (by linarith [mul_nonneg hp.κ_nonneg hVs.le]))
      (by have := hp.δ₂_nonneg; have := hp.μ_pos; positivity)
  let mS := S[xstar] * exp (-(C₀ + S[xstar]) / S[xstar])
  let mV := V[xstar] * exp (-(C₀ + V[xstar]) / V[xstar])
  let mE := E[xstar] * exp (-(C₀ + E[xstar]) / E[xstar])
  let mI := I[xstar] * exp (-(C₀ / endemicCI p xstar + I[xstar]) / I[xstar])
  let mL := L[xstar] * exp (-(C₀ / endemicCL p xstar + L[xstar]) / L[xstar])
  let m : ℝ := min (min mS mV) (min mE (min mI mL))
  have hm_pos : 0 < m := by
    have hmS : 0 < mS := mul_pos hSs (exp_pos _)
    have hmV : 0 < mV := mul_pos hVs (exp_pos _)
    have hmE : 0 < mE := mul_pos hE (exp_pos _)
    have hmI : 0 < mI := mul_pos hIs (exp_pos _)
    have hmL : 0 < mL := mul_pos hLs (exp_pos _)
    exact lt_min (lt_min hmS hmV) (lt_min hmE (lt_min hmI hmL))
  have hmem_of_le : ∀ {y : State}, y ∈ feasible →
      0 < S[y] → 0 < V[y] → 0 < E[y] → 0 < I[y] → 0 < L[y] →
      endemicLyapunov p xstar y ≤ C₀ → ∀ i, m ≤ y i := by
    intro y hy hSy hVy hEy hIy hLy hly i
    have hvS := volterra_nonneg hSs hSy
    have hvV := volterra_nonneg hVs hVy
    have hvE := volterra_nonneg hE hEy
    have hvI := mul_nonneg hCI_pos.le (volterra_nonneg hIs hIy)
    have hvL := mul_nonneg hCL_pos.le (volterra_nonneg hLs hLy)
    have hbS : volterra S[xstar] S[y] ≤ C₀ := by simp only [endemicLyapunov] at hly; linarith
    have hbV : volterra V[xstar] V[y] ≤ C₀ := by simp only [endemicLyapunov] at hly; linarith
    have hbE : volterra E[xstar] E[y] ≤ C₀ := by simp only [endemicLyapunov] at hly; linarith
    have hbI : volterra I[xstar] I[y] ≤ C₀ / endemicCI p xstar := by
      rw [le_div_iff₀ hCI_pos]; simp only [endemicLyapunov] at hly; linarith
    have hbL : volterra L[xstar] L[y] ≤ C₀ / endemicCL p xstar := by
      rw [le_div_iff₀ hCL_pos]; simp only [endemicLyapunov] at hly; linarith
    rcases i with (⟨i⟩ | ⟨i⟩) | ⟨i⟩ <;> fin_cases i
    · exact ((le_min_iff.1 (le_min_iff.1 le_rfl).2).1).trans (le_of_volterra_le hE hEy hbE)
    · exact ((le_min_iff.1 (le_min_iff.1 (le_min_iff.1 le_rfl).2).2).1).trans
        (le_of_volterra_le hIs hIy hbI)
    · exact ((le_min_iff.1 (le_min_iff.1 (le_min_iff.1 le_rfl).2).2).2).trans
        (le_of_volterra_le hLs hLy hbL)
    · exact ((le_min_iff.1 (le_min_iff.1 le_rfl).1).1).trans (le_of_volterra_le hSs hSy hbS)
    · exact ((le_min_iff.1 (le_min_iff.1 le_rfl).1).2).trans (le_of_volterra_le hVs hVy hbV)
  let K : Set State := {y ∈ feasible | (∀ i, m ≤ y i) ∧ endemicLyapunov p xstar y ≤ C₀}
  have hK_pos : ∀ y ∈ K, 0 < S[y] ∧ 0 < V[y] ∧ 0 < E[y] ∧ 0 < I[y] ∧ 0 < L[y] := fun y hy =>
    ⟨hm_pos.trans_le (hy.2.1 _), hm_pos.trans_le (hy.2.1 _), hm_pos.trans_le (hy.2.1 _),
     hm_pos.trans_le (hy.2.1 _), hm_pos.trans_le (hy.2.1 _)⟩
  have hK_compact : IsCompact K := by
    have hK_sub : K ⊆ feasible := fun _ hy => hy.1
    refine IsCompact.of_isClosed_subset feasible_isCompact ?_ hK_sub
    have h1 : IsClosed {y : State | ∀ i, m ≤ y i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hcont_on : ContinuousOn (endemicLyapunov p xstar) {y : State | ∀ i, m ≤ y i} :=
      fun y hy => (endemicLyapunov_continuousAt (p := p) (hm_pos.trans_le (hy _))
        (hm_pos.trans_le (hy _)) (hm_pos.trans_le (hy _)) (hm_pos.trans_le (hy _))
        (hm_pos.trans_le (hy _)) hSs hVs hE hIs hLs).continuousWithinAt
    have h2 : IsClosed {y : State | (∀ i, m ≤ y i) ∧ endemicLyapunov p xstar y ≤ C₀} :=
      hcont_on.preimage_isClosed_of_isClosed h1 isClosed_Iic
    exact feasible_isClosed.inter h2
  have hK_lip : ∃ L : NNReal, LipschitzOnWith L (field p) K := by
    obtain ⟨L, hL⟩ := field_lipschitzOn_feasible p
    exact ⟨L, hL.mono (fun _ hy => hy.1)⟩
  have hK_inv : IsForwardInvariant (field p) K := by
    intro y₀ hy₀
    obtain ⟨φ, hφ0, hφ⟩ := exists_isSolution hp hy₀.1
    refine ⟨φ, isSolution_to_integralCurveOn hφ, hφ0, fun t ht => ?_⟩
    have hφK : ∀ s, 0 ≤ s → φ s ∈ feasible := fun s hs => hφ.mem_feasible hp (hφ0.symm ▸ hy₀.1) hs
    obtain ⟨hS0, hV0, hE0, hI0, hL0⟩ := hK_pos y₀ hy₀
    rw [← hφ0] at hS0 hV0 hE0 hI0 hL0
    obtain ⟨hSt, hVt, hEt, hIt, hLt⟩ := pos_of_pos_at hp hρ hφ hφK hS0 hV0 hE0 hI0 hL0 ht
    have hanti := endemic_lyapunov_antitone hp hρ hε₁ hf hSs hVs hE hIs hLs hφ hφK
      hS0 hV0 hE0 hI0 hL0
    have hly : endemicLyapunov p xstar (φ t) ≤ C₀ :=
      (hanti le_rfl ht ht).trans (by dsimp only; rw [hφ0]; exact hy₀.2.2)
    exact ⟨hφK t ht, hmem_of_le (hφK t ht) hSt hVt hEt hIt hLt hly, hly⟩
  have hγK : ∀ t, 0 ≤ t → γ t ∈ K := fun t ht => by
    obtain ⟨hSt, hVt, hEt, hIt, hLt⟩ := hγ_pos t ht
    have hly : endemicLyapunov p xstar (γ t) ≤ C₀ := hγ_anti le_rfl ht ht
    exact ⟨hxK (t + 1) (by linarith), hmem_of_le (hxK (t + 1) (by linarith))
      hSt hVt hEt hIt hLt hly, hly⟩
  obtain ⟨L, hL⟩ := hK_lip
  have hLas := lasalle_invariant_of_antitoneOn hK_compact hL hK_inv
    (isSolution_to_integralCurveOn hγ_sol) hγK
    (fun y hy => by
      obtain ⟨hSy, hVy, hEy, hIy, hLy⟩ := hK_pos y hy
      exact endemicLyapunov_continuousAt (p := p) hSy hVy hEy hIy hLy hSs hVs hE hIs hLs)
    hγ_anti (Z := {xstar}) (fun y hy φ hφ hφ0 hφK hV => ?_)
  · have hγ_tend : Tendsto γ atTop (𝓝 xstar) := tendsto_nhds.2 fun U hU hxU =>
      hLas.2.2 U hU (largestInvariantSubset_subset.trans (singleton_subset_iff.2 hxU))
    have hshift : Tendsto (fun t : ℝ => t - 1) atTop atTop := by
      simpa [sub_eq_add_neg] using
        (tendsto_id : Tendsto id atTop atTop).atTop_add
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => (-1 : ℝ)) atTop (𝓝 (-1)))
    exact (hγ_tend.comp hshift).congr (fun t => by simp [γ])
  · have hφd : ∀ t, HasDerivAt φ (field p (φ t)) t := hφ
    have hφ_pos : ∀ t, 0 < S[φ t] ∧ 0 < V[φ t] ∧ 0 < E[φ t] ∧ 0 < I[φ t] ∧ 0 < L[φ t] :=
      fun t => hK_pos (φ t) (hφK t)
    have hder0 : endemicLyapunovDeriv p xstar (φ 0) = 0 := by
      obtain ⟨hS0, hV0, hE0, hI0, hL0⟩ := hφ_pos 0
      have hd1 := hasDerivAt_endemicLyapunov hp hρ hε₁ hf hSs hVs hE hIs hLs
        (hφd 0) hS0 hV0 hE0 hI0 hL0
      have hd0 : HasDerivAt (fun _ : ℝ => endemicLyapunov p xstar y) 0 0 := hasDerivAt_const 0 _
      exact hd1.unique (hd0.congr_of_eventuallyEq (Eventually.of_forall hV))
    obtain ⟨hS0, hV0, hE0, hI0, hL0⟩ := hφ_pos 0
    obtain ⟨hSeq, hVeq, hIE, hLE⟩ := endemicLyapunovDeriv_eq_zero hp hβ hSs hVs hE hIs hLs
      hS0 hV0 hE0 hI0 hL0 hder0
    have hS_const : ∀ t, S[φ t] = S[xstar] := fun t => by
      obtain ⟨hSt, hVt, hEt, hIt, hLt⟩ := hφ_pos t
      have hd1 := hasDerivAt_endemicLyapunov hp hρ hε₁ hf hSs hVs hE hIs hLs
        (hφd t) hSt hVt hEt hIt hLt
      have hd0 : HasDerivAt (fun _ : ℝ => endemicLyapunov p xstar y) 0 t := hasDerivAt_const t _
      have hdt := hd1.unique (hd0.congr_of_eventuallyEq (Eventually.of_forall hV))
      exact (endemicLyapunovDeriv_eq_zero hp hβ hSs hVs hE hIs hLs
        hSt hVt hEt hIt hLt hdt).1
    have hdS : HasDerivAt (fun t => S[φ t]) (field p (φ 0) (Sum.inr 0)) 0 :=
      hasDerivAt_pi.1 (hφd 0) (Sum.inr 0)
    have hfS0 : field p (φ 0) (Sum.inr 0) = 0 :=
      hdS.unique ((hasDerivAt_const 0 S[xstar]).congr_of_eventuallyEq
        (Eventually.of_forall hS_const))
    have hfSx : field p xstar (Sum.inr 0) = 0 := congrFun hf _
    dsimp only [field, Sum.elim_inr, Matrix.cons_val_zero] at hfS0 hfSx
    rw [hρ, hSeq, hVeq] at hfS0
    rw [hρ] at hfSx
    have hIL_eq : I[φ 0] + L[φ 0] = I[xstar] + L[xstar] := by
      have h1 : p.β * S[xstar] * (I[φ 0] + L[φ 0]) = p.β * S[xstar] * (I[xstar] + L[xstar]) := by
        linarith
      exact (mul_eq_mul_left_iff.1 h1).resolve_right (mul_pos hβ hSs).ne'
    have hE_eq : E[φ 0] = E[xstar] := by
      have hI_mul : I[φ 0] = (E[φ 0] / E[xstar]) * I[xstar] := by
        rw [← hIE]; field_simp
      have hL_mul : L[φ 0] = (E[φ 0] / E[xstar]) * L[xstar] := by
        rw [← hLE]; field_simp
      have h1 : (E[φ 0] / E[xstar]) * (I[xstar] + L[xstar]) = I[xstar] + L[xstar] := by linarith
      have hdiv : E[φ 0] / E[xstar] = 1 :=
        (mul_eq_right₀ (by linarith)).1 h1
      exact (div_eq_one_iff_eq hE.ne').1 hdiv
    have hI_eq : I[φ 0] = I[xstar] := by
      rw [hE_eq, div_self hE.ne'] at hIE
      exact (div_eq_one_iff_eq hIs.ne').1 hIE
    have hL_eq : L[φ 0] = L[xstar] := by
      rw [hE_eq, div_self hE.ne'] at hLE
      exact (div_eq_one_iff_eq hLs.ne').1 hLE
    rw [mem_singleton_iff, ← hφ0]
    refine funext_iff.2 ?_
    simp only [Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two]
    exact ⟨⟨hE_eq, hI_eq, hL_eq⟩, hSeq, hVeq⟩

private theorem endemic_lyapunovStable {p : Params} (hp : p.IsAdmissible) (hρ : p.ρ = 0)
    (hε₁ : p.ε₁ = 0) (hε : 0 < p.ε) (hγ₀ : 0 < p.γ) (hγ₁ : p.γ < 1) (hR : 1 < R0 p)
    {xstar : State} (hxstar : xstar ∈ feasible) (hf : field p xstar = 0)
    (hE : 0 < E[xstar]) :
    ∀ η > 0, ∃ δ > 0, ∀ x : ℝ → State, IsSolution p x → x 0 ∈ feasible →
      ‖x 0 - xstar‖ < δ → ∀ t, 0 ≤ t → ‖x t - xstar‖ < η := by
  intro η hη
  obtain ⟨hβ, hSs, hIs, hLs⟩ := endemic_pos hp hρ hγ₀ hγ₁ hR hxstar hf hE
  have hVs := endemic_V_pos hp hε hxstar hf hSs
  have hCI_pos : 0 < endemicCI p xstar :=
    div_pos (mul_pos hβ (by linarith [mul_nonneg hp.κ_nonneg hVs.le]))
      (by have := hp.δ₁_nonneg; have := hp.μ_pos; positivity)
  have hCL_pos : 0 < endemicCL p xstar :=
    div_pos (mul_pos hβ (by linarith [mul_nonneg hp.κ_nonneg hVs.le]))
      (by have := hp.δ₂_nonneg; have := hp.μ_pos; positivity)
  let δ₀ : ℝ := (1 / 2) * min (min S[xstar] V[xstar]) (min E[xstar] (min I[xstar] L[xstar]))
  have hδ₀_pos : 0 < δ₀ := by
    have := lt_min (lt_min hSs hVs) (lt_min hE (lt_min hIs hLs))
    positivity
  let K_sq : ℝ := max (2 : ℝ) (max (2 / endemicCI p xstar) (2 / endemicCL p xstar))
  have hK_sq_pos : 0 < K_sq := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hcont := endemicLyapunov_continuousAt (p := p) hSs hVs hE hIs hLs hSs hVs hE hIs hLs
  have hly0 : endemicLyapunov p xstar xstar = 0 := by
    simp only [endemicLyapunov, volterra, div_self hSs.ne', div_self hVs.ne', div_self hE.ne',
      div_self hIs.ne', div_self hLs.ne', log_one, sub_self, mul_zero, add_zero]
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.continuousAt_iff.1 hcont (η ^ 2 / K_sq)
    (div_pos (sq_pos_of_pos hη) hK_sq_pos)
  refine ⟨min δ₀ δ₁, lt_min hδ₀_pos hδ₁_pos, fun x hx hx0 hδ t ht => ?_⟩
  have hxK : ∀ s, 0 ≤ s → x s ∈ feasible := fun s hs => hx.mem_feasible hp hx0 hs
  have h0_coord : ∀ i, |x 0 i - xstar i| ≤ ‖x 0 - xstar‖ := fun i => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x 0 - xstar) i
  have h0_lt_δ₀ : ‖x 0 - xstar‖ < δ₀ := lt_of_lt_of_le hδ (min_le_left _ _)
  have hS0 : 0 < S[x 0] := by
    have h1 := h0_coord (Sum.inr 0)
    have h2 : δ₀ ≤ (1 / 2) * S[xstar] :=
      mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    linarith [(abs_le.1 h1).1]
  have hV0 : 0 < V[x 0] := by
    have h1 := h0_coord (Sum.inr 1)
    have h2 : δ₀ ≤ (1 / 2) * V[xstar] :=
      mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    linarith [(abs_le.1 h1).1]
  have hE0 : 0 < E[x 0] := by
    have h1 := h0_coord (Sum.inl (Sum.inl 0))
    have h2 : δ₀ ≤ (1 / 2) * E[xstar] :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    linarith [(abs_le.1 h1).1]
  have hI0 : 0 < I[x 0] := by
    have h1 := h0_coord (Sum.inl (Sum.inr 0))
    have h2 : δ₀ ≤ (1 / 2) * I[xstar] := mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num)
    linarith [(abs_le.1 h1).1]
  have hL0 : 0 < L[x 0] := by
    have h1 := h0_coord (Sum.inl (Sum.inr 1))
    have h2 : δ₀ ≤ (1 / 2) * L[xstar] := mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num)
    linarith [(abs_le.1 h1).1]
  obtain ⟨hSt, hVt, hEt, hIt, hLt⟩ := pos_of_pos_at hp hρ hx hxK hS0 hV0 hE0 hI0 hL0 ht
  have hanti := endemic_lyapunov_antitone hp hρ hε₁ hf hSs hVs hE hIs hLs hx hxK
    hS0 hV0 hE0 hI0 hL0
  have hly_lt : endemicLyapunov p xstar (x t) < η ^ 2 / K_sq := by
    have h1 : endemicLyapunov p xstar (x t) ≤ endemicLyapunov p xstar (x 0) := hanti le_rfl ht ht
    have h2 : dist (x 0) xstar < δ₁ := (lt_of_lt_of_le hδ (min_le_right _ _))
    have h3 := hδ₁_ball h2
    rw [hly0, Real.dist_eq, sub_zero] at h3
    exact h1.trans_lt (lt_of_abs_lt h3)
  have hsq : ∀ i, (x t i - xstar i) ^ 2 < η ^ 2 := fun i => by
    have hxt := hxK t ht
    have hvS := volterra_nonneg hSs hSt
    have hvV := volterra_nonneg hVs hVt
    have hvE := volterra_nonneg hE hEt
    have hvI := mul_nonneg hCI_pos.le (volterra_nonneg hIs hIt)
    have hvL := mul_nonneg hCL_pos.le (volterra_nonneg hLs hLt)
    have hS1 := coord_le_one hxt (Sum.inr 0)
    have hV1 := coord_le_one hxt (Sum.inr 1)
    have hE1 := coord_le_one hxt (Sum.inl (Sum.inl 0))
    have hI1 := coord_le_one hxt (Sum.inl (Sum.inr 0))
    have hL1 := coord_le_one hxt (Sum.inl (Sum.inr 1))
    have hSs1 := coord_le_one hxstar (Sum.inr 0)
    have hVs1 := coord_le_one hxstar (Sum.inr 1)
    have hEs1 := coord_le_one hxstar (Sum.inl (Sum.inl 0))
    have hIs1 := coord_le_one hxstar (Sum.inl (Sum.inr 0))
    have hLs1 := coord_le_one hxstar (Sum.inl (Sum.inr 1))
    rcases i with (⟨i⟩ | ⟨i⟩) | ⟨i⟩ <;> fin_cases i
    · have := sq_le_volterra hE hEt hEs1 hE1
      have hly : volterra E[xstar] E[x t] ≤ endemicLyapunov p xstar (x t) := by
        simp only [endemicLyapunov]; linarith
      calc (E[x t] - E[xstar]) ^ 2 ≤ 2 * 1 * volterra E[xstar] E[x t] := this
        _ < η ^ 2 := by
          have : 2 * volterra E[xstar] E[x t] ≤ K_sq * endemicLyapunov p xstar (x t) :=
            mul_le_mul (le_max_left _ _) hly (volterra_nonneg hE hEt) hK_sq_pos.le
          have hlt : K_sq * endemicLyapunov p xstar (x t) < η ^ 2 := by
            calc K_sq * endemicLyapunov p xstar (x t) < K_sq * (η ^ 2 / K_sq) :=
                  mul_lt_mul_of_pos_left hly_lt hK_sq_pos
              _ = η ^ 2 := mul_div_cancel₀ _ hK_sq_pos.ne'
          linarith
    · have := sq_le_volterra hIs hIt hIs1 hI1
      have hly : endemicCI p xstar * volterra I[xstar] I[x t] ≤ endemicLyapunov p xstar (x t) := by
        simp only [endemicLyapunov]; linarith
      have h2CI : 2 / endemicCI p xstar ≤ K_sq := (le_max_left _ _).trans (le_max_right _ _)
      have hK_mul : 2 * volterra I[xstar] I[x t] ≤ K_sq * endemicLyapunov p xstar (x t) := by
        have h1 : 2 * volterra I[xstar] I[x t] =
            (2 / endemicCI p xstar) * (endemicCI p xstar * volterra I[xstar] I[x t]) := by
          field_simp
        rw [h1]
        exact mul_le_mul h2CI hly hvI hK_sq_pos.le
      have hlt : K_sq * endemicLyapunov p xstar (x t) < η ^ 2 := by
        calc K_sq * endemicLyapunov p xstar (x t) < K_sq * (η ^ 2 / K_sq) :=
              mul_lt_mul_of_pos_left hly_lt hK_sq_pos
          _ = η ^ 2 := mul_div_cancel₀ _ hK_sq_pos.ne'
      change (I[x t] - I[xstar]) ^ 2 < η ^ 2; linarith
    · have := sq_le_volterra hLs hLt hLs1 hL1
      have hly : endemicCL p xstar * volterra L[xstar] L[x t] ≤ endemicLyapunov p xstar (x t) := by
        simp only [endemicLyapunov]; linarith
      have h2CL : 2 / endemicCL p xstar ≤ K_sq := (le_max_right _ _).trans (le_max_right _ _)
      have hK_mul : 2 * volterra L[xstar] L[x t] ≤ K_sq * endemicLyapunov p xstar (x t) := by
        have h1 : 2 * volterra L[xstar] L[x t] =
            (2 / endemicCL p xstar) * (endemicCL p xstar * volterra L[xstar] L[x t]) := by
          field_simp
        rw [h1]
        exact mul_le_mul h2CL hly hvL hK_sq_pos.le
      have hlt : K_sq * endemicLyapunov p xstar (x t) < η ^ 2 := by
        calc K_sq * endemicLyapunov p xstar (x t) < K_sq * (η ^ 2 / K_sq) :=
              mul_lt_mul_of_pos_left hly_lt hK_sq_pos
          _ = η ^ 2 := mul_div_cancel₀ _ hK_sq_pos.ne'
      change (L[x t] - L[xstar]) ^ 2 < η ^ 2; linarith
    · have := sq_le_volterra hSs hSt hSs1 hS1
      have hly : volterra S[xstar] S[x t] ≤ endemicLyapunov p xstar (x t) := by
        simp only [endemicLyapunov]; linarith
      have hlt : K_sq * endemicLyapunov p xstar (x t) < η ^ 2 := by
        calc K_sq * endemicLyapunov p xstar (x t) < K_sq * (η ^ 2 / K_sq) :=
              mul_lt_mul_of_pos_left hly_lt hK_sq_pos
          _ = η ^ 2 := mul_div_cancel₀ _ hK_sq_pos.ne'
      have : 2 * volterra S[xstar] S[x t] ≤ K_sq * endemicLyapunov p xstar (x t) :=
        mul_le_mul (le_max_left _ _) hly hvS hK_sq_pos.le
      change (S[x t] - S[xstar]) ^ 2 < η ^ 2; linarith
    · have := sq_le_volterra hVs hVt hVs1 hV1
      have hly : volterra V[xstar] V[x t] ≤ endemicLyapunov p xstar (x t) := by
        simp only [endemicLyapunov]; linarith
      have hlt : K_sq * endemicLyapunov p xstar (x t) < η ^ 2 := by
        calc K_sq * endemicLyapunov p xstar (x t) < K_sq * (η ^ 2 / K_sq) :=
              mul_lt_mul_of_pos_left hly_lt hK_sq_pos
          _ = η ^ 2 := mul_div_cancel₀ _ hK_sq_pos.ne'
      have : 2 * volterra V[xstar] V[x t] ≤ K_sq * endemicLyapunov p xstar (x t) :=
        mul_le_mul (le_max_left _ _) hly hvV hK_sq_pos.le
      change (V[x t] - V[xstar]) ^ 2 < η ^ 2; linarith
  rw [pi_norm_lt_iff hη]
  intro i
  rw [Real.norm_eq_abs, Pi.sub_apply]
  exact abs_lt.2 (abs_lt_of_sq_lt_sq' (hsq i) hη.le)

/-- **Theorem 3, global stability of the endemic equilibrium.** For admissible parameters with
`ρ = 0`, `ε₁ = 0`, `0 < ε`, `0 < γ < 1` and `R₀ > 1`, let `x⋆` be an equilibrium in `Ω` with `E > 0`
(it exists and is unique by `existsUnique_endemic`). Then `x⋆` is stable for forward solutions in
`Ω`, and every forward solution that starts in `Ω` with `E + I + L > 0` tends to `x⋆`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 3, Theorem 3 and
Appendix B. -/
public theorem endemic_globallyStable {p : Params} (hp : p.IsAdmissible) (hρ : p.ρ = 0)
    (hε₁ : p.ε₁ = 0) (hε : 0 < p.ε) (hγ₀ : 0 < p.γ) (hγ₁ : p.γ < 1) (hR : 1 < R0 p)
    {xstar : State} (hxstar : xstar ∈ feasible) (hf : field p xstar = 0)
    (hE : 0 < xstar (Sum.inl (Sum.inl 0))) :
    (∀ η > 0, ∃ δ > 0, ∀ x : ℝ → State, IsSolution p x → x 0 ∈ feasible →
      ‖x 0 - xstar‖ < δ → ∀ t, 0 ≤ t → ‖x t - xstar‖ < η) ∧
    ∀ x : ℝ → State, IsSolution p x → x 0 ∈ feasible →
      0 < x 0 (Sum.inl (Sum.inl 0)) + x 0 (Sum.inl (Sum.inr 0)) + x 0 (Sum.inl (Sum.inr 1)) →
      Tendsto x atTop (𝓝 xstar) :=
  ⟨endemic_lyapunovStable hp hρ hε₁ hε hγ₀ hγ₁ hR hxstar hf hE,
   fun _ hx hx0 hEIL => endemic_tendsto hp hρ hε₁ hε hγ₀ hγ₁ hR hxstar hf hE hx hx0 hEIL⟩

end Endemic

end WantedExt.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationWanted
