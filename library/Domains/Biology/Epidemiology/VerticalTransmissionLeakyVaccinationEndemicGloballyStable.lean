/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination
import Domains.Biology.Epidemiology.SEIRGlobalStability
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.LyapunovStability
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Global stability of the endemic SVEIL equilibrium

Once infection is present, all five compartments are positive at positive times. A weighted
sum of logarithmic divergences controls perturbations of the equilibrium. Its dissipation
forces convergence of the susceptible and vaccinated fractions. The sum `S + V + E` obeys a
scalar relaxation equation driven by `S + V`, so `E` also converges. Two more scalar
relaxations give convergence of `I` and `L`.
-/

open Filter Topology Set Real
open MathlibExt.Biology.Epidemiology.SEIRVital (volterra volterra_nonneg hasDerivAt_volterra
  sq_le_volterra)
open Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination

namespace WantedExt.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationWanted

noncomputable section

private abbrev Compartment := (Fin 1 ⊕ Fin 2) ⊕ Fin 2
local notation "ex" => (Sum.inl (Sum.inl 0) : Compartment)
local notation "sev" => (Sum.inl (Sum.inr 0) : Compartment)
local notation "mild" => (Sum.inl (Sum.inr 1) : Compartment)
local notation "sus" => (Sum.inr 0 : Compartment)
local notation "vac" => (Sum.inr 1 : Compartment)

private structure Regime (p : Params) : Prop extends p.IsAdmissible where
  rho : p.ρ = 0
  epsOne : p.ε₁ = 0
  eps : 0 < p.ε
  severe : 0 < p.γ
  mildFrac : 0 < 1 - p.γ
  beta : 0 < p.β

variable {p : Params} {z y : State} {x : ℝ → State}

private lemma le_one_of_feasible (hy : y ∈ feasible) (j : Compartment) : y j ≤ 1 :=
  (Finset.single_le_sum (f := y) (fun i _ => hy.1 i) (Finset.mem_univ j)).trans hy.2

-- At an interior time a vanishing coordinate is a local minimum, hence has zero rate.
-- The inflows then rule out every zero unless the whole infected block is zero.
private lemma positive_of_inflows (h : Regime p) (hy : y ∈ feasible)
    (hz : ∀ j, y j = 0 → field p y j = 0) (hi : 0 < y ex + y sev + y mild) :
    ∀ j, 0 < y j := by
  have pos (j : Compartment) (hj : y j = 0 → 0 < field p y j) : 0 < y j :=
    (hy.1 j).lt_of_ne fun he => (hj he.symm).ne' (hz j he.symm)
  have hs := pos sus fun he => by
    simpa [field, he, h.rho] using
      add_pos_of_pos_of_nonneg h.μ_pos (mul_nonneg h.ω_nonneg (hy.1 vac))
  have hv := pos vac fun he => by
    simp [field, he, h.epsOne, mul_pos h.eps hs]
  have he := pos ex fun he => by
    have hl : 0 < y sev + y mild := by linarith
    simpa [field, he] using
      add_pos_of_pos_of_nonneg (mul_pos (mul_pos h.beta hs) hl)
        (mul_nonneg (mul_nonneg (mul_nonneg h.κ_nonneg h.β_nonneg) hv.le) hl.le)
  have hi₁ := pos sev fun heq => by
    simpa [field, heq] using mul_pos (mul_pos h.α_pos h.severe) he
  have hi₂ := pos mild fun heq => by
    simpa [field, heq] using mul_pos (mul_pos h.α_pos h.mildFrac) he
  simp only [Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two]
  exact ⟨⟨he, hi₁, hi₂⟩, hs, hv⟩

private lemma positive_after_zero (h : Regime p) (hx : IsSolution p x) (hx₀ : x 0 ∈ feasible)
    (hi : 0 < x 0 ex + x 0 sev + x 0 mild) {t : ℝ} (ht : 0 < t) : ∀ j, 0 < x t j := by
  have hxΩ := fun s (hs : 0 ≤ s) => hx.mem_feasible h.toIsAdmissible hx₀ hs
  refine positive_of_inflows h (hxΩ t ht.le) (fun j hj => ?_) ?_
  · have hm : IsLocalMin (fun s => x s j) t := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hj.le.trans ((hxΩ s (le_of_lt hs)).1 j)
    exact hm.hasDerivAt_eq_zero (hasDerivAt_pi.mp (hx t ht.le) j)
  · let a := p.μ + p.δ₁ + p.δ₂
    have bound := le_exp_mul_of_hasDerivWithinAt_Ici
      (u := fun s => -(x s ex + x s sev + x s mild)) (a := a)
      (u' := fun s => -(field p (x s) ex + field p (x s) sev + field p (x s) mild))
      (fun s hs => by
        have d := hasDerivAt_pi.mp (hx s hs)
        exact (((d ex).add (d sev)).add (d mild)).neg.hasDerivWithinAt)
      (fun s hs => by
        have hn := (hxΩ s hs).1
        have hl := add_nonneg (hn sev) (hn mild)
        simp only [field, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
          h.rho, h.epsOne, a]
        linarith only [mul_nonneg (mul_nonneg h.β_nonneg (hn sus)) hl,
          mul_nonneg (mul_nonneg (mul_nonneg h.κ_nonneg h.β_nonneg) (hn vac)) hl,
          mul_nonneg h.δ₁_nonneg (add_nonneg (hn ex) (hn mild)),
          mul_nonneg h.δ₂_nonneg (add_nonneg (hn ex) (hn sev))]) ht.le
    exact neg_neg_iff_pos.mp
      (bound.trans_lt (mul_neg_of_pos_of_neg (exp_pos _) (neg_lt_zero.mpr hi)))

/-! ### Entropy and the contributions of individual transitions -/

private def slopeGap (a u : ℝ) := 1 - a / u

private lemma entry_bound {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    slopeGap a u ≤ log (u / a) := by
  have h := log_le_sub_one_of_pos (div_pos ha hu)
  rw [log_div ha.ne' hu.ne'] at h
  rw [slopeGap, log_div hu.ne' ha.ne']
  linarith

private lemma transfer_bound {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) :
    (slopeGap b v - slopeGap a u) * u ≤ a * (log (v / b) - log (u / a)) := by
  have h := log_le_sub_one_of_pos (div_pos (div_pos hu ha) (div_pos hv hb))
  rw [log_div (div_pos hu ha).ne' (div_pos hv hb).ne'] at h
  calc
    _ = a * (1 - u / a / (v / b)) := by unfold slopeGap; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) ha.le

private lemma incidence_bound {a b c u v w : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    (slopeGap b v - slopeGap a u) * u * w ≤
      a * volterra c w + a * c * (log (v / b) - log (u / a)) := by
  have h := log_le_sub_one_of_pos (div_pos (mul_pos (div_pos hu ha) (div_pos hw hc))
    (div_pos hv hb))
  rw [log_div (mul_pos (div_pos hu ha) (div_pos hw hc)).ne' (div_pos hv hb).ne',
    log_mul (div_pos hu ha).ne' (div_pos hw hc).ne'] at h
  calc
    _ = a * (w - c) + a * c * (1 - (u / a * (w / c)) / (v / b)) := by
      unfold slopeGap; field_simp; ring
    _ ≤ _ := by unfold volterra; linarith only [mul_le_mul_of_nonneg_left h (mul_pos ha hc).le]

private lemma exit_eq {a u : ℝ} (hu : 0 < u) :
    slopeGap a u * u = volterra a u + a * log (u / a) := by
  rw [slopeGap, volterra, sub_mul, div_mul_cancel₀ _ hu.ne']
  ring

-- Weight each infectious class by its equilibrium transmission coefficient divided by
-- its removal rate. The negative Volterra term cancels the two incidence contributions.
private lemma stage_bound {a b u v r d C : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (hv : 0 < v) (hr : 0 < r) (hd : 0 < d) (hC : 0 < C) (heq : r * a = d * b) :
    C / d * (slopeGap b v * (r * u - d * v)) ≤ C * b * (volterra a u / a) - C * volterra b v := by
  have h := transfer_bound ha hb hu hv
  have hk : slopeGap b v * u ≤ volterra a u + a * log (v / b) := by
    rw [sub_mul, exit_eq hu] at h
    linarith
  have he : r * volterra a u = d * b * (volterra a u / a) := by rw [← heq]; field_simp
  calc
    _ = C / d * (r * (slopeGap b v * u) - d * (slopeGap b v * v)) := by ring
    _ ≤ C / d * (r * (volterra a u + a * log (v / b)) - d * (slopeGap b v * v)) := by gcongr
    _ = _ := by
      rw [exit_eq hv, mul_add, he, ← mul_assoc r, heq]
      field_simp
      ring

private def coeff (p : Params) (z : State) : ℝ := p.β * z sus + p.κ * p.β * z vac

private def weight (p : Params) (z : State) : State :=
  Sum.elim (Sum.elim ![1] ![coeff p z / (p.δ₁ + p.μ), coeff p z / (p.δ₂ + p.μ)]) ![1, 1]

private lemma coeff_pos (h : Regime p) (hz : ∀ j, 0 < z j) : 0 < coeff p z :=
  add_pos_of_pos_of_nonneg (mul_pos h.beta (hz sus))
    (mul_nonneg (mul_nonneg h.κ_nonneg h.β_nonneg) (hz vac).le)

private lemma weight_pos (h : Regime p) (hz : ∀ j, 0 < z j) : ∀ j, 0 < weight p z j := by
  simp only [Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two]
  exact ⟨⟨one_pos, div_pos (coeff_pos h hz) (add_pos_of_nonneg_of_pos h.δ₁_nonneg h.μ_pos),
    div_pos (coeff_pos h hz) (add_pos_of_nonneg_of_pos h.δ₂_nonneg h.μ_pos)⟩, one_pos, one_pos⟩

private def energy (p : Params) (z y : State) := ∑ j, weight p z j * volterra (z j) (y j)

private def rate (p : Params) (z y : State) :=
  ∑ j, weight p z j * (slopeGap (z j) (y j) * field p y j)

private lemma energy_deriv (hz : ∀ j, 0 < z j) (hx : IsSolution p x) {t : ℝ} (ht : 0 ≤ t)
    (hy : ∀ j, 0 < x t j) : HasDerivAt (fun s => energy p z (x s)) (rate p z (x t)) t := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hd := hasDerivAt_pi.mp (hx t ht) j
  have hv := hasDerivAt_volterra (hz j).ne' (hy j).ne'
  exact (hv.comp t hd).const_mul (weight p z j)

private lemma balance (h : Regime p) (hf : field p z = 0) :
    (p.α + p.μ) * z ex = coeff p z * (z sev + z mild) ∧
    p.α * p.γ * z ex = (p.δ₁ + p.μ) * z sev ∧
    p.α * (1 - p.γ) * z ex = (p.δ₂ + p.μ) * z mild ∧
    p.μ - p.β * z sus * (z sev + z mild) + p.ω * z vac - (p.ε + p.μ) * z sus = 0 ∧
    p.ε * z sus - p.ω * z vac - p.κ * p.β * z vac * (z sev + z mild) - p.μ * z vac = 0 := by
  have he := congrFun hf ex
  have hs := congrFun hf sus
  have hv := congrFun hf vac
  simp only [field, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    h.rho, h.epsOne, zero_mul, add_zero, sub_zero, Pi.zero_apply] at he hs hv
  exact ⟨by unfold coeff; linarith only [he], sub_eq_zero.mp (congrFun hf sev),
    sub_eq_zero.mp (congrFun hf mild), hs, hv⟩

private lemma infected_cost (h : Regime p) (hf : field p z = 0) (hz : ∀ j, 0 < z j)
    (hy : ∀ j, 0 < y j) :
    weight p z sev * (slopeGap (z sev) (y sev) * field p y sev) +
      weight p z mild * (slopeGap (z mild) (y mild) * field p y mild) ≤
      (p.α + p.μ) * volterra (z ex) (y ex) -
        coeff p z * (volterra (z sev) (y sev) + volterra (z mild) (y mild)) := by
  obtain ⟨he, hi, hl, -⟩ := balance h hf
  have h₁ := stage_bound (hz ex) (hz sev) (hy ex) (hy sev) (mul_pos h.α_pos h.severe)
    (add_pos_of_nonneg_of_pos h.δ₁_nonneg h.μ_pos) (coeff_pos h hz) hi
  have h₂ := stage_bound (hz ex) (hz mild) (hy ex) (hy mild) (mul_pos h.α_pos h.mildFrac)
    (add_pos_of_nonneg_of_pos h.δ₂_nonneg h.μ_pos) (coeff_pos h hz) hl
  refine (add_le_add h₁ h₂).trans (le_of_eq ?_)
  rw [sub_add_sub_comm, ← add_mul, ← mul_add, ← he, mul_assoc,
    mul_div_cancel₀ _ (hz ex).ne', mul_add (coeff p z)]

private lemma incidence_pair (hz : ∀ j, 0 < z j) (hy : ∀ j, 0 < y j) (j : Compartment) :
    (slopeGap (z ex) (y ex) - slopeGap (z j) (y j)) * y j * (y sev + y mild) ≤
      z j * (volterra (z sev) (y sev) + volterra (z mild) (y mild)) +
        z j * (z sev + z mild) * (log (y ex / z ex) - log (y j / z j)) := by
  have b := fun k => incidence_bound (hz j) (hz ex) (hz k) (hy j) (hy ex) (hy k)
  linarith only [b sev, b mild]

-- All logarithms cancel by the three equilibrium balances. The two demographic exits
-- leave a strictly negative term away from the equilibrium S and V coordinates.
private lemma rate_le (h : Regime p) (hf : field p z = 0) (hz : ∀ j, 0 < z j)
    (hy : ∀ j, 0 < y j) :
    rate p z y ≤ -p.μ * (volterra (z sus) (y sus) + volterra (z vac) (y vac)) := by
  obtain ⟨he, -, -, hs, hv⟩ := balance h hf
  have hc := infected_cost h hf hz hy
  unfold coeff at hc he
  simp only [rate, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
  refine (add_le_add (add_le_add le_rfl hc) le_rfl).trans ?_
  simp only [weight, field, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    h.rho, h.epsOne, one_mul, zero_mul, add_zero, sub_zero]
  have := h.μ_pos
  have := h.β_nonneg
  have := h.κ_nonneg
  have := h.ω_nonneg
  have := h.ε_nonneg
  linear_combination
    p.μ * entry_bound (hz sus) (hy sus) +
    p.ε * transfer_bound (hz sus) (hz vac) (hy sus) (hy vac) +
    p.ω * transfer_bound (hz vac) (hz sus) (hy vac) (hy sus) +
    p.β * incidence_pair hz hy sus +
    (p.κ * p.β) * incidence_pair hz hy vac +
    log (y sus / z sus) * hs + log (y vac / z vac) * hv - log (y ex / z ex) * he -
    (p.α + p.μ) * exit_eq (a := z ex) (hy ex) -
    p.μ * exit_eq (a := z sus) (hy sus) - p.μ * exit_eq (a := z vac) (hy vac)

/-! ### Stability and dissipation along solutions -/

private lemma energy_nonneg (h : Regime p) (hz : ∀ j, 0 < z j) (hy : ∀ j, 0 < y j) :
    0 ≤ energy p z y :=
  Finset.sum_nonneg fun j _ => mul_nonneg (weight_pos h hz j).le (volterra_nonneg (hz j) (hy j))

private lemma energy_small (h : Regime p) (hz : ∀ j, 0 < z j) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝 z, (∀ j, 0 < y j) ∧ ∀ j, energy p z y < weight p z j * (η ^ 2 / 2) := by
  have hc : ContinuousAt (energy p z) z := by
    unfold energy ContinuousAt
    refine tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul ?_
    exact (hasDerivAt_volterra (hz j).ne' (hz j).ne').continuousAt.tendsto.comp
      ((continuous_apply j).tendsto z)
  have he : energy p z z = 0 := by
    simp [energy, volterra, fun j => (hz j).ne']
  refine Eventually.and (eventually_all.2 fun j => (continuous_apply j).continuousAt.eventually
    (lt_mem_nhds (hz j))) (eventually_all.2 fun j => hc.eventually (gt_mem_nhds ?_))
  rw [he]
  exact mul_pos (weight_pos h hz j) (by positivity)

private lemma norm_lt_of_energy (h : Regime p) (hzΩ : z ∈ feasible) (hz : ∀ j, 0 < z j)
    (hyΩ : y ∈ feasible) (hy : ∀ j, 0 < y j) {η : ℝ} (hη : 0 < η)
    (he : ∀ j, energy p z y < weight p z j * (η ^ 2 / 2)) : ‖y - z‖ < η := by
  refine (pi_norm_lt_iff hη).2 fun j => ?_
  have hb : volterra (z j) (y j) < η ^ 2 / 2 := by
    apply lt_of_mul_lt_mul_left _ (weight_pos h hz j).le
    exact lt_of_le_of_lt (Finset.single_le_sum (f := fun k => weight p z k * volterra (z k) (y k))
      (fun k _ => mul_nonneg (weight_pos h hz k).le (volterra_nonneg (hz k) (hy k)))
      (Finset.mem_univ j)) (he j)
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hsq := sq_le_volterra (hz j) (hy j) (le_one_of_feasible hzΩ j) (le_one_of_feasible hyΩ j)
  nlinarith [sq_abs (y j - z j)]

private lemma energy_drop (hz : ∀ j, 0 < z j) (hx : IsSolution p x) {s t d : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (hpos : ∀ r ∈ Icc s t, ∀ j, 0 < x r j)
    (hd : ∀ r ∈ Icc s t, rate p z (x r) ≤ -d) :
    energy p z (x t) ≤ energy p z (x s) - d * (t - s) := by
  have hder (r : ℝ) (hr : r ∈ Icc s t) := (energy_deriv hz hx (hs.trans hr.1) (hpos r hr)).add
    ((hasDerivAt_id' r).const_mul d)
  have ha : AntitoneOn (fun r => energy p z (x r) + d * r) (Icc s t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => rate p z (x r) + d * 1)
      (convex_Icc _ _) (fun r hr => (hder r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hder r (interior_subset hr)).hasDerivWithinAt)
      (fun r hr => by linarith only [hd r (interior_subset hr)])
  linarith only [ha (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst]

private lemma energy_mono (h : Regime p) (hf : field p z = 0) (hz : ∀ j, 0 < z j)
    (hx : IsSolution p x) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hpos : ∀ r ∈ Icc s t, ∀ j, 0 < x r j) : energy p z (x t) ≤ energy p z (x s) := by
  simpa using energy_drop hz hx hs hst hpos (d := 0) (fun r hr => by
    have hp := hpos r hr
    rw [neg_zero]
    exact (rate_le h hf hz hp).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.μ_pos.le)
      (add_nonneg (volterra_nonneg (hz sus) (hp sus)) (volterra_nonneg (hz vac) (hp vac)))))

private lemma stable (h : Regime p) (hf : field p z = 0) (hzΩ : z ∈ feasible) (hz : ∀ j, 0 < z j)
    {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ x : ℝ → State, IsSolution p x → x 0 ∈ feasible →
      ‖x 0 - z‖ < δ → ∀ t, 0 ≤ t → ‖x t - z‖ < η := by
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp (energy_small h hz hη)
  refine ⟨δ, hδ, fun x hx hx₀ hinit t ht => ?_⟩
  rw [← dist_eq_norm] at hinit
  obtain ⟨h₀, he⟩ := hnear hinit
  have hp (s : ℝ) (hs : 0 ≤ s) : ∀ j, 0 < x s j := by
    rcases hs.eq_or_lt with heq | hlt
    · rwa [← heq]
    exact positive_after_zero h hx hx₀ (add_pos (add_pos (h₀ ex) (h₀ sev)) (h₀ mild)) hlt
  exact norm_lt_of_energy h hzΩ hz (hx.mem_feasible h.toIsAdmissible hx₀ ht) (hp t ht) hη
    fun j => (energy_mono h hf hz hx le_rfl ht fun r hr => hp r hr.1).trans_lt (he j)

private lemma in_box (hy : y ∈ feasible) : y ∈ Icc (0 : State) 1 :=
  ⟨hy.1, le_one_of_feasible hy⟩

private lemma solution_lipschitz (h : Regime p) (hx : IsSolution p x) (hx₀ : x 0 ∈ feasible) :
    ∃ K, LipschitzOnWith K x (Ici 0) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : State)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_field p).continuous.continuousOn
  refine ⟨C.toNNReal, (convex_Ici _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun t => field p (x t)) (fun t ht => (hx t ht).hasDerivWithinAt) ?_⟩
  intro t ht
  exact NNReal.coe_le_coe.mp ((hC _ (in_box (hx.mem_feasible h.toIsAdmissible hx₀ ht))).trans
    (Real.le_coe_toNNReal C))

private lemma uninfected_limit (h : Regime p) (hf : field p z = 0) (hzΩ : z ∈ feasible)
    (hz : ∀ j, 0 < z j) (hx : IsSolution p x) (hx₀ : x 0 ∈ feasible)
    (hp : ∀ t : ℝ, 0 < t → ∀ j, 0 < x t j) {j : Compartment} (hj : j = sus ∨ j = vac) :
    Tendsto (fun t => x t j) atTop (𝓝 (z j)) := by
  obtain ⟨K, hK⟩ := solution_lipschitz h hx hx₀
  have pos (s : ℝ) (hs : 1 ≤ s) := hp s (zero_lt_one.trans_le hs)
  rw [tendsto_iff_dist_tendsto_zero]
  refine MathlibExt.Analysis.ODE.BarrierDissipation.tendsto_zero_of_dissipation
    (W := fun t => energy p z (x t)) (t₀ := 1) (m := 0) (M := K)
    (fun s hs t _ hst => energy_mono h hf hz hx (zero_le_one.trans hs) hst
      (fun r hr => pos r (le_trans hs hr.1)))
    (fun t ht => energy_nonneg h hz (pos t ht)) (fun _ _ => dist_nonneg) ?_ ?_
  · intro s t hs hst
    have hs₀ := zero_le_one.trans hs
    have hb := hK.dist_le_mul t (hs₀.trans hst) s hs₀
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)] at hb
    exact (sub_le_iff_le_add.mpr (dist_triangle (x t j) (x s j) (z j))).trans
      ((dist_le_pi_dist (x t) (x s) j).trans hb)
  · intro ε hε
    refine ⟨p.μ * (ε ^ 2 / 2), mul_pos h.μ_pos (by positivity), fun s t hs hst hε' => ?_⟩
    refine energy_drop hz hx (zero_le_one.trans hs) hst (fun r hr => pos r (hs.trans hr.1)) ?_
    intro r hr
    have hr₁ := hs.trans hr.1
    have hpr := pos r hr₁
    have hyΩ := hx.mem_feasible h.toIsAdmissible hx₀ (zero_le_one.trans hr₁)
    have heps := hε' r hr
    rw [Real.dist_eq] at heps
    have hb : ε ^ 2 / 2 ≤ volterra (z j) (x r j) := by
      have hsq := sq_le_volterra (hz j) (hpr j) (le_one_of_feasible hzΩ j)
        (le_one_of_feasible hyΩ j)
      nlinarith only [hsq, sq_abs (x r j - z j), pow_le_pow_left₀ hε.le heps 2]
    refine (rate_le h hf hz hpr).trans ?_
    rw [neg_mul, neg_le_neg_iff]
    apply mul_le_mul_of_nonneg_left _ h.μ_pos.le
    rcases hj with rfl | rfl
    · exact hb.trans (le_add_of_nonneg_right (volterra_nonneg (hz vac) (hpr vac)))
    · exact hb.trans (le_add_of_nonneg_left (volterra_nonneg (hz sus) (hpr sus)))

/-! ### Recovering the infected block -/

-- Adding the first three equations in S,V,E order removes the incidence terms.
private lemma sve_rate (p : Params) (y : State) :
    field p y ex + (field p y sus + field p y vac) =
      p.μ + p.α * (y sus + y vac) - (p.α + p.μ) * (y ex + (y sus + y vac)) := by
  simp [field]
  ring

private lemma relaxation {u f : ℝ → ℝ} {a l b : ℝ} (ha : 0 < a)
    (hd : ∀ t, 0 ≤ t → HasDerivAt u (f t - a * u t) t) (hf : Tendsto f atTop (𝓝 b))
    (hb : b = a * l) : Tendsto u atTop (𝓝 l) := by
  refine tendsto_of_hasDerivAt_mul_sub (w := fun t => f t / a) ha (fun t ht => ?_) ?_
  · convert hd t ht using 1
    rw [mul_sub, mul_div_cancel₀ _ ha.ne']
  · simpa only [hb, mul_div_cancel_left₀ _ ha.ne'] using hf.div_const a

private lemma attracts (h : Regime p) (hf : field p z = 0) (hzΩ : z ∈ feasible) (hz : ∀ j, 0 < z j)
    (hx : IsSolution p x) (hx₀ : x 0 ∈ feasible) (hi : 0 < x 0 ex + x 0 sev + x 0 mild) :
    Tendsto x atTop (𝓝 z) := by
  have hp := fun t (ht : 0 < t) => positive_after_zero h hx hx₀ hi ht
  have hs := uninfected_limit h hf hzΩ hz hx hx₀ hp (Or.inl rfl)
  have hv := uninfected_limit h hf hzΩ hz hx hx₀ hp (Or.inr rfl)
  have hd := fun t (ht : 0 ≤ t) => hasDerivAt_pi.mp (hx t ht)
  have hsum : Tendsto (fun t => x t ex + (x t sus + x t vac)) atTop
      (𝓝 (z ex + (z sus + z vac))) := by
    refine relaxation (add_pos h.α_pos h.μ_pos) (fun t ht => ?_)
      (((hs.add hv).const_mul p.α).const_add p.μ) ?_
    · rw [← sve_rate]
      exact (hd t ht ex).add ((hd t ht sus).add (hd t ht vac))
    · have heq := sve_rate p z
      simp only [hf, Pi.zero_apply, add_zero] at heq
      exact sub_eq_zero.mp heq.symm
  have he : Tendsto (fun t => x t ex) atTop (𝓝 (z ex)) := by
    simpa only [add_sub_cancel_right] using hsum.sub (hs.add hv)
  obtain ⟨-, hi₁, hi₂, -⟩ := balance h hf
  rw [tendsto_pi_nhds]
  simp only [Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two]
  exact ⟨⟨he, relaxation (add_pos_of_nonneg_of_pos h.δ₁_nonneg h.μ_pos)
    (fun t ht => hd t ht sev) (he.const_mul (p.α * p.γ)) hi₁,
    relaxation (add_pos_of_nonneg_of_pos h.δ₂_nonneg h.μ_pos)
      (fun t ht => hd t ht mild) (he.const_mul (p.α * (1 - p.γ))) hi₂⟩, hs, hv⟩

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
      Tendsto x atTop (𝓝 xstar) := by
  have hβ : 0 < p.β := hp.β_nonneg.lt_of_ne fun he => by
    rw [R0_eq hp, hρ, ← he] at hR
    norm_num at hR
  have h : Regime p := ⟨hp, hρ, hε₁, hε, hγ₀, sub_pos.mpr hγ₁, hβ⟩
  have hz := positive_of_inflows h hxstar (fun j _ => congrFun hf j)
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hE (hxstar.1 sev)) (hxstar.1 mild))
  exact ⟨fun _ hη => stable h hf hxstar hz hη, fun _ hx hx₀ hi => attracts h hf hxstar hz hx hx₀ hi⟩

end

end WantedExt.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationWanted
