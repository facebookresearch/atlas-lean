/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination
import MathlibExt.Analysis.ODE.LaSalle
import MathlibExt.Analysis.ODE.LyapunovStability
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global stability of the disease-free equilibrium

For admissible parameters of the SVEIL model with `R₀ ≤ 1`, the disease-free equilibrium `P₀`
is Lyapunov stable and globally attractive for forward solutions in the feasible region `Ω`
(proved via an exponentially corrected Lyapunov functional on the infected compartments).

## References

* [Y. Li, X. Liu and L. Wang, *Modelling the Transmission Dynamics and Control of Mumps in
  Mainland China* (Section 3, Theorem 2 and Appendix B)][li2018mumps]
-/

namespace WantedExt.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationWanted

open Filter Topology Set Real
open Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination
open MathlibExt.Analysis.ODE

private abbrev ei : (Fin 1 ⊕ Fin 2) ⊕ Fin 2 := .inl (.inl 0)
private abbrev ii : (Fin 1 ⊕ Fin 2) ⊕ Fin 2 := .inl (.inr 0)
private abbrev li : (Fin 1 ⊕ Fin 2) ⊕ Fin 2 := .inl (.inr 1)
private abbrev si : (Fin 1 ⊕ Fin 2) ⊕ Fin 2 := .inr 0
private abbrev vi : (Fin 1 ⊕ Fin 2) ⊕ Fin 2 := .inr 1

private abbrev J (y : State) := y ii + y li
private abbrev U (y : State) := 1 - y si - y vi - y ei
private abbrev k (p : Params) := p.ε + p.ω + p.μ

private lemma region {y : State} (hy : y ∈ feasible) :
    0 ≤ J y ∧ J y ≤ U y ∧ U y ≤ 1 ∧ y si ≤ 1 := by
  have h := hy.2
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two] at h
  have hn := hy.1
  dsimp [J, U, ei, ii, li, si, vi] at *
  constructor
  · exact add_nonneg (hn _) (hn _)
  have := hn (Sum.inl (Sum.inl 0)); have := hn (Sum.inr 0); have := hn (Sum.inr 1)
  have := hn (Sum.inl (Sum.inr 0)); have := hn (Sum.inl (Sum.inr 1))
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma k_pos {p : Params} (hp : p.IsAdmissible) : 0 < k p :=
  add_pos_of_nonneg_of_pos (add_nonneg hp.ε_nonneg hp.ω_nonneg) hp.μ_pos

private lemma balances {p : Params} (hp : p.IsAdmissible) :
    k p * S0 p = p.ω + p.μ ∧ S0 p + V0 p = 1 ∧ 0 < S0 p := by
  have hk := k_pos hp
  exact ⟨mul_div_cancel₀ _ hk.ne', by rw [S0, V0, ← add_div, div_eq_iff hk.ne']; ring,
    div_pos (add_pos_of_nonneg_of_pos hp.ω_nonneg hp.μ_pos) hk⟩

-- Normalize the coefficient of E to one. The critical contact coefficient c is positive
-- even when the actual contact rate is zero or one of the two infectious classes is unused.
private structure Weights (p : Params) where
  a : ℝ
  b : ℝ
  c : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  threshold : p.β * susceptiblePool p ≤ c
  severe : a * (p.δ₁ + p.μ) = c
  mild : b * (p.δ₂ + p.μ) = c
  exposed : a * (p.α * p.γ) + b * (p.α * (1 - p.γ)) = p.α + p.ε₁ + p.μ - p.ρ * p.μ

private lemma exists_weights {p : Params} (hp : p.IsAdmissible) (hR : R0 p ≤ 1) :
    Nonempty (Weights p) := by
  constructor
  let q := p.α * (p.γ / (p.δ₁ + p.μ) + (1 - p.γ) / (p.δ₂ + p.μ))
  have h₁ := add_pos_of_nonneg_of_pos hp.δ₁_nonneg hp.μ_pos
  have h₂ := add_pos_of_nonneg_of_pos hp.δ₂_nonneg hp.μ_pos
  have hg := sub_nonneg.mpr hp.γ_le_one
  have hq : 0 < q := by
    apply mul_pos hp.α_pos
    rcases eq_or_lt_of_le hp.γ_nonneg with h | h
    · rw [← h]; positivity
    · exact add_pos_of_pos_of_nonneg (div_pos h h₁) (div_nonneg hg h₂.le)
  let c := (p.α + p.ε₁ + p.μ - p.ρ * p.μ) / q
  have hρ := mul_le_mul_of_nonneg_right hp.ρ_le_one hp.μ_pos.le
  have hc : 0 < c := div_pos (by linarith [hp.α_pos, hp.ε₁_nonneg]) hq
  refine ⟨c / _, c / _, c, div_pos hc h₁, div_pos hc h₂, hc, ?_, div_mul_cancel₀ _ h₁.ne',
    div_mul_cancel₀ _ h₂.ne', ?_⟩
  · rw [R0_eq hp, div_le_one (by linarith [hp.α_pos, hp.ε₁_nonneg, hp.μ_pos])] at hR
    apply (le_div_iff₀ hq).2
    dsimp [q]; linarith only [hR]
  · calc
      _ = c * q := by dsimp [q]; ring
      _ = _ := div_mul_cancel₀ _ hq.ne'

private abbrev W (a b : ℝ) (y : State) := y ei + a * y ii + b * y li

private lemma weighted_rate {p : Params} (w : Weights p) (y : State) :
    W w.a w.b (field p y) = (p.β * (y si + p.κ * y vi) - w.c) * J y := by
  change (_ + _ + _ - _ + w.a * (p.α * p.γ * y ei - (p.δ₁ + p.μ) * y ii) +
    w.b * (p.α * (1 - p.γ) * y ei - (p.δ₂ + p.μ) * y li)) = _
  dsimp only [J]
  linear_combination y ei * w.exposed - y ii * w.severe - y li * w.mild

private lemma weighted_deriv {p : Params} {x : ℝ → State} {t : ℝ}
    (h : HasDerivAt x (field p (x t)) t) (a b : ℝ) :
    HasDerivAt (fun r => W a b (x r)) (W a b (field p (x t))) t :=
  (((hasDerivAt_pi.1 h ei).add ((hasDerivAt_pi.1 h ii).const_mul a)).add
    ((hasDerivAt_pi.1 h li).const_mul b))

private abbrev load (p : Params) (y : State) :=
  p.ω * (U y + y ei) + p.ρ * p.μ * y ei + p.β * y si * J y

private lemma load_nonneg {p : Params} (hp : p.IsAdmissible) {y : State} (hy : y ∈ feasible) :
    0 ≤ load p y := by
  have hr := region hy
  exact add_nonneg (add_nonneg (mul_nonneg hp.ω_nonneg (add_nonneg (hr.1.trans hr.2.1) (hy.1 _)))
    (mul_nonneg (mul_nonneg hp.ρ_nonneg hp.μ_pos.le) (hy.1 _)))
    (mul_nonneg (mul_nonneg hp.β_nonneg (hy.1 _)) hr.1)

private lemma s_rate {p : Params} (hp : p.IsAdmissible) (y : State) :
    field p y si = -k p * (y si - S0 p) - load p y := by
  change p.μ - p.ρ * p.μ * y ei - p.β * y si * J y + p.ω * y vi - (p.ε + p.μ) * y si = _
  dsimp only [load, U, k]
  linear_combination -(balances hp).1

private lemma u_deriv {p : Params} {x : ℝ → State} {t : ℝ} (hx : HasDerivAt x (field p (x t)) t) :
    HasDerivAt (fun r => U (x r)) (p.α * x t ei - p.μ * U (x t)) t := by
  refine ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pi.1 hx si)).sub
    (hasDerivAt_pi.1 hx vi)).sub (hasDerivAt_pi.1 hx ei)).congr_deriv ?_
  dsimp [field, U, si, vi, ei, ii, li]
  ring

private lemma pool_gap {p : Params} (hp : p.IsAdmissible) (y : State) :
    y si + p.κ * y vi - susceptiblePool p =
      (1 - p.κ) * (y si - S0 p) - p.κ * (U y + y ei) := by
  dsimp only [U, susceptiblePool]
  linear_combination -p.κ * (balances hp).2.1

private lemma coord_dist (p : Params) (y : State) (n) : |y n - dfe p n| ≤ ‖y - dfe p‖ :=
  norm_le_pi_norm (y - dfe p) n

private lemma s_upper {p : Params} (hp : p.IsAdmissible) {x : ℝ → State}
    (hx : IsSolution p x) (h₀ : x 0 ∈ feasible) {t : ℝ} (ht : 0 ≤ t) :
    x t si - S0 p ≤ exp (-k p * t) * ‖x 0 - dfe p‖ := by
  apply le_trans (le_exp_mul_of_hasDerivWithinAt_Ici (u := fun t => x t si - S0 p)
    (u' := fun t => field p (x t) si) (a := k p)
    (fun t ht => ((hasDerivAt_pi.1 (hx t ht) si).sub_const _).hasDerivWithinAt)
    (fun t ht => by rw [s_rate hp]; linarith [load_nonneg hp (hx.mem_feasible hp h₀ ht)]) ht)
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (coord_dist p (x 0) si)) (exp_pos _).le

variable {p : Params}

private lemma w_nonneg (w : Weights p) {y : State} (hy : y ∈ feasible) : 0 ≤ W w.a w.b y :=
  add_nonneg (add_nonneg (hy.1 _) (mul_nonneg w.a_pos.le (hy.1 _)))
    (mul_nonneg w.b_pos.le (hy.1 _))

private lemma w_rate_le (hp : p.IsAdmissible) (w : Weights p) {y : State} (hy : y ∈ feasible)
    {r : ℝ} (hr : 0 ≤ r) (hs : y si - S0 p ≤ r) : W w.a w.b (field p y) ≤ p.β * r := by
  have hgap := pool_gap hp y
  have h := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hp.κ_le_one)
  have hU := (region hy).1.trans (region hy).2.1
  have hpool : y si + p.κ * y vi ≤ susceptiblePool p + r := by
    nlinarith only [hgap, h, mul_nonneg hp.κ_nonneg hr,
      mul_nonneg hp.κ_nonneg (add_nonneg hU (hy.1 ei))]
  rw [weighted_rate w]
  have hcoef : p.β * (y si + p.κ * y vi) - w.c ≤ p.β * r := by
    linarith only [mul_le_mul_of_nonneg_left hpool hp.β_nonneg, w.threshold, mul_add p.β
      (susceptiblePool p) r]
  exact (mul_le_mul_of_nonneg_right hcoef (region hy).1).trans
    (mul_le_of_le_one_right (mul_nonneg hp.β_nonneg hr) ((region hy).2.1.trans (region hy).2.2.1))

private noncomputable abbrev scale (p : Params) (a b : ℝ) := 1 + a + b + p.β / k p

-- Integrate the transient excess in the derivative of W. The correction tends to zero,
-- so W itself has a limit, although W need not decrease from time zero.
private lemma weight_control (hp : p.IsAdmissible) (w : Weights p) {x : ℝ → State}
    (hx : IsSolution p x) (h₀ : x 0 ∈ feasible) :
    (∀ t ≥ 0, W w.a w.b (x t) ≤ scale p w.a w.b * ‖x 0 - dfe p‖) ∧
      ∃ d, Tendsto (fun t => W w.a w.b (x t)) atTop (𝓝 d) := by
  let r := ‖x 0 - dfe p‖
  let C := p.β / k p * r
  let z := fun t : ℝ => W w.a w.b (x t) + C * exp (-k p * t)
  have hr : 0 ≤ r := norm_nonneg _
  have hC : 0 ≤ C := mul_nonneg (div_nonneg hp.β_nonneg (k_pos hp).le) hr
  have hcancel : C * k p = p.β * r := by
    dsimp only [C]; rw [mul_right_comm, div_mul_cancel₀ _ (k_pos hp).ne']
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt z
      (W w.a w.b (field p (x t)) + C * (exp (-k p * t) * (-k p))) t := by
    have he := (((hasDerivAt_id t).const_mul (-k p)).exp.const_mul C)
    simpa only [id_eq, mul_one] using (weighted_deriv (hx t ht) w.a w.b).fun_add he
  have hanti : AntitoneOn z (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    have hw := w_rate_le hp w (hx.mem_feasible hp h₀ ht')
      (mul_nonneg (exp_pos _).le hr) (s_upper hp hx h₀ ht')
    nlinarith only [hw, congrArg (· * exp (-k p * t)) hcancel]
  have hz₀ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ z t := add_nonneg (w_nonneg w (hx.mem_feasible hp h₀ ht))
    (mul_nonneg hC (exp_pos _).le)
  constructor
  · intro t ht
    have h := hanti (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
    simp only [z, mul_zero, exp_zero, mul_one] at h
    have hi (n : Fin 1 ⊕ Fin 2) : x 0 (.inl n) ≤ r :=
      (le_abs_self _).trans (by simpa [dfe, r] using coord_dist p (x 0) (.inl n))
    dsimp only [W, scale, C] at h ⊢
    change _ ≤ (1 + w.a + w.b + p.β / k p) * r
    nlinarith only [h, mul_nonneg hC (exp_pos (-k p * t)).le, hi (.inl 0),
      mul_le_mul_of_nonneg_left (hi (.inr 0)) w.a_pos.le,
      mul_le_mul_of_nonneg_left (hi (.inr 1)) w.b_pos.le]
  · let g := fun t : ℝ => z (max t 0)
    have hg : Antitone g := fun s t h => hanti (le_max_right _ _) (le_max_right _ _)
      (max_le_max_right 0 h)
    have hlim := tendsto_atTop_ciInf hg (show BddBelow (range g) from
      ⟨0, by rintro _ ⟨t, rfl⟩; exact hz₀ _ (le_max_right _ _)⟩)
    have hz : Tendsto z atTop (𝓝 (iInf g)) := hlim.congr' ((eventually_ge_atTop 0).mono
      fun t ht => by simp [g, max_eq_left ht])
    have he := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (k_pos hp))
    refine ⟨_, (hz.sub (he.const_mul C)).congr fun t => ?_⟩
    change W w.a w.b (x t) + C * exp (-k p * t) - C * exp (-(k p * t)) = _
    rw [neg_mul, add_sub_cancel_right]

-- A bounded entire solution of u' ≤ -a u cannot be positive: start the comparison T
-- time units in the past, then send T to infinity.
private lemma entire_upper {u v : ℝ → ℝ} {a B : ℝ} (ha : 0 < a) (hd : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t, v t ≤ -a * u t) (hB : ∀ t, u t ≤ B) (t : ℝ) : u t ≤ 0 := by
  have hl := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).mul_const B
  rw [zero_mul] at hl
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have h := le_exp_mul_of_hasDerivWithinAt_Ici (a := a)
    (u := fun s => u (t - T + s)) (u' := fun s => v (t - T + s))
    (fun s _ => (HasDerivAt.comp_const_add (t - T) s (hd _)).hasDerivWithinAt) (fun s _ => hv _) hT
  rw [sub_add_cancel, add_zero] at h
  simpa only [Function.comp_apply, id_eq, neg_mul] using h.trans
    (mul_le_mul_of_nonneg_left (hB _) (exp_pos _).le)

private lemma zero_of_constant_weight (hp : p.IsAdmissible) (w : Weights p) {x : ℝ → State}
    (hx : IsIntegralCurve x (fun _ => field p)) (hK : ∀ t, x t ∈ feasible) {d : ℝ}
    (hd : ∀ t, W w.a w.b (x t) = d) : ∀ t, J (x t) = 0 := by
  have hS (t : ℝ) : x t si ≤ S0 p := by
    have h := entire_upper (u := fun t => x t si - S0 p) (v := fun t => field p (x t) si)
      (B := 1 - S0 p) (k_pos hp)
      (fun t => (hasDerivAt_pi.1 (hx t) si).sub_const _) (fun t => by
        rw [s_rate hp]; linarith [load_nonneg hp (hK t)])
      (fun t => sub_le_sub_right (region (hK t)).2.2.2 _) t
    linarith
  intro t
  by_contra hne
  have hJ := lt_of_le_of_ne (region (hK t)).1 (Ne.symm hne)
  have hzero := (weighted_deriv (hx t) w.a w.b).unique
    ((hasDerivAt_const t d).congr_of_eventuallyEq (Eventually.of_forall hd))
  rw [weighted_rate w] at hzero
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hne)
  have hβ : 0 < p.β := by
    rcases hp.β_nonneg.eq_or_lt with h | h
    · rw [← h, zero_mul] at heq; linarith [w.c_pos]
    · exact h
  have hpool : susceptiblePool p ≤ x t si + p.κ * x t vi :=
    (le_of_mul_le_mul_left (w.threshold.trans heq.ge) hβ)
  have hgap := pool_gap hp (x t)
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.κ_le_one) (sub_nonpos.mpr (hS t))
  have hU : 0 < U (x t) + x t ei := by linarith [(region (hK t)).2.1, (hK t).1 ei]
  have hκ : p.κ = 0 := by
    by_contra hn
    linarith only [hpool, hgap, h₁, mul_pos (lt_of_le_of_ne hp.κ_nonneg (Ne.symm hn)) hU]
  simp only [susceptiblePool, hκ, zero_mul, add_zero] at hpool
  have he := le_antisymm (hS t) hpool
  have hm : IsLocalMax (fun s => x s si) t := Eventually.of_forall fun s => (hS s).trans he.ge
  have hrate : field p (x t) si = 0 := hm.hasDerivAt_eq_zero (hasDerivAt_pi.1 (hx t) si)
  rw [s_rate hp, he, sub_self, mul_zero, zero_sub, neg_eq_zero] at hrate
  have hspos : 0 < x t si := he.symm ▸ (balances hp).2.2
  have hcontact := mul_pos (mul_pos hβ hspos) hJ
  dsimp only [load] at hrate
  linarith only [hrate, hcontact, mul_nonneg hp.ω_nonneg hU.le,
    mul_nonneg (mul_nonneg hp.ρ_nonneg hp.μ_pos.le) ((hK t).1 ei)]

-- Once the infectious coordinates vanish on an entire orbit, the equations for J, U and S
-- successively fix all the other coordinates.
private lemma entire_eq_dfe (hp : p.IsAdmissible) {x : ℝ → State}
    (hx : IsIntegralCurve x (fun _ => field p)) (hK : ∀ t, x t ∈ feasible)
    (hJ : ∀ t, J (x t) = 0) (t : ℝ) : x t = dfe p := by
  have hi (s : ℝ) : x s ii = 0 := by linarith only [hJ s, (hK s).1 ii, (hK s).1 li]
  have hl (s : ℝ) : x s li = 0 := by linarith only [hJ s, hi s]
  have he (s : ℝ) : x s ei = 0 := by
    have hd := ((hasDerivAt_pi.1 (hx s) ii).add (hasDerivAt_pi.1 (hx s) li)).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hJ))
    change p.α * p.γ * x s ei - (p.δ₁ + p.μ) * x s ii +
      (p.α * (1 - p.γ) * x s ei - (p.δ₂ + p.μ) * x s li) = 0 at hd
    rw [hi s, hl s] at hd
    exact (mul_eq_zero.mp (show p.α * x s ei = 0 by linarith only [hd])).resolve_left hp.α_pos.ne'
  have hu (s : ℝ) : U (x s) = 0 := by
    apply le_antisymm _ ((region (hK s)).1.trans (region (hK s)).2.1)
    exact entire_upper hp.μ_pos (fun r => u_deriv (hx r))
      (fun r => by rw [he r]; simp [neg_mul]) (fun r => (region (hK r)).2.2.1) s
  have hsrate (s : ℝ) : field p (x s) si = -k p * (x s si - S0 p) := by
    rw [s_rate hp]; simp only [load, hu s, he s, hJ s, add_zero, mul_zero, sub_zero]
  have hsupper := entire_upper (k_pos hp)
    (fun r => (hasDerivAt_pi.1 (hx r) si).sub_const (S0 p)) (fun r => (hsrate r).le)
    (fun r => sub_le_sub_right (region (hK r)).2.2.2 _) t
  have hslower := entire_upper (k_pos hp)
    (fun r => (hasDerivAt_pi.1 (hx r) si).const_sub (S0 p)) (fun r => by linarith only [hsrate r])
    (fun r => sub_le_self (S0 p) ((hK r).1 si)) t
  have hs : x t si = S0 p := by linarith only [hsupper, hslower]
  have hv : x t vi = V0 p := by linarith only [hu t, he t, hs, (balances hp).2.1]
  apply funext_iff.2
  simp only [Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two]
  exact ⟨⟨he t, hi t, hl t⟩, hs, hv⟩

private lemma compact_feasible : IsCompact feasible := by
  have h : feasible = Icc (0 : State) 1 ∩ {y | ∑ n, y n ≤ (1 : ℝ)} := by
    ext y
    constructor
    · intro hy
      exact ⟨⟨hy.1, fun i => (Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)).trans
        hy.2⟩, hy.2⟩
    · exact fun h => ⟨h.1.1, h.2⟩
  rw [h]
  exact isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)

private lemma attraction (hp : p.IsAdmissible) (w : Weights p) {x : ℝ → State}
    (hx : IsSolution p x) (h₀ : x 0 ∈ feasible) : Tendsto x atTop (𝓝 (dfe p)) := by
  have hK (t : ℝ) (ht : 0 ≤ t) : x t ∈ feasible := hx.mem_feasible hp h₀ ht
  have hclosed {y : State} (hy : MapClusterPt y atTop x) : y ∈ feasible :=
    compact_feasible.isClosed.mem_of_mapClusterPt hy ((eventually_ge_atTop 0).mono hK)
  have hinv : IsForwardInvariant (field p) feasible := by
    intro y hy
    obtain ⟨φ, he, hφ⟩ := exists_isSolution hp hy
    exact ⟨φ, fun t ht => (hφ t ht).hasDerivWithinAt, he, fun _ ht =>
      hφ.mem_feasible hp (he ▸ hy) ht⟩
  obtain ⟨L, hL⟩ := (contDiff_field p).locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact compact_feasible
  have hΩ := isInvariant_setOf_mapClusterPt compact_feasible hL hinv
    (fun t ht => (hx t ht).hasDerivWithinAt) hK
  obtain ⟨d, hd⟩ := (weight_control hp w hx h₀).2
  have hW : Continuous (W w.a w.b) := by unfold W; fun_prop
  have hsub : {y | MapClusterPt y atTop x} ⊆ {dfe p} := by
    intro y hy
    obtain ⟨φ, hφ, hφ₀, hφΩ⟩ := hΩ y hy
    have hc (t : ℝ) : W w.a w.b (φ t) = d := by
      have h' := (hφΩ t : MapClusterPt (φ t) atTop x).continuousAt_comp hW.continuousAt
      exact eq_of_nhds_neBot (h'.clusterPt.mono hd)
    have hφK := fun t => hclosed (hφΩ t)
    rw [← hφ₀]
    exact entire_eq_dfe hp hφ hφK (zero_of_constant_weight hp w hφ hφK hc) 0
  exact tendsto_nhds.2 fun O hO hmem => eventually_mem_of_setOf_mapClusterPt_subset
    compact_feasible hK hsub hO (singleton_subset_iff.mpr hmem)

private lemma upper_barrier {u v : ℝ → ℝ} {a H : ℝ} (hd : ∀ t ≥ 0, HasDerivAt u (v t) t)
    (hv : ∀ t ≥ 0, v t ≤ -a * (u t - H)) (h0 : u 0 ≤ H) {t : ℝ} (ht : 0 ≤ t) : u t ≤ H := by
  have h := le_exp_mul_of_hasDerivWithinAt_Ici (a := a) (u := fun s => u s - H)
    (fun s hs => ((hd s hs).sub_const H).hasDerivWithinAt) hv ht
  exact sub_nonpos.mp (h.trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr h0)))

private lemma infection_bound (hp : p.IsAdmissible) (w : Weights p) :
    ∃ B > 0, ∀ x : ℝ → State, IsSolution p x → x 0 ∈ feasible →
      ∀ t ≥ 0, x t ei + J (x t) ≤ B * ‖x 0 - dfe p‖ := by
  let m := min 1 (min w.a w.b)
  have hm : 0 < m := lt_min one_pos (lt_min w.a_pos w.b_pos)
  have hs : 0 < scale p w.a w.b := by
    dsimp only [scale]; linarith [w.a_pos, w.b_pos, div_nonneg hp.β_nonneg (k_pos hp).le]
  refine ⟨scale p w.a w.b / m, div_pos hs hm, fun x hx h₀ t ht => ?_⟩
  have hn := (hx.mem_feasible hp h₀ ht).1
  apply le_of_mul_le_mul_left (a := m) _ hm
  calc
    m * (x t ei + J (x t)) ≤ W w.a w.b (x t) := by
      dsimp only [J, W]
      linarith only [mul_le_mul_of_nonneg_right (min_le_left 1 (min w.a w.b)) (hn ei),
        mul_le_mul_of_nonneg_right ((min_le_right 1 _).trans (min_le_left w.a w.b)) (hn ii),
        mul_le_mul_of_nonneg_right ((min_le_right 1 _).trans (min_le_right w.a w.b)) (hn li),
        show m = min 1 (min w.a w.b) from rfl, one_mul (x t ei)]
    _ ≤ scale p w.a w.b * ‖x 0 - dfe p‖ := (weight_control hp w hx h₀).1 t ht
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ hm.ne']

-- Pass the bound on infection through the two stable scalar equations. Here b bounds E + J,
-- d bounds U, and f bounds the nonnegative forcing in the susceptible equation.
private lemma state_bound (hp : p.IsAdmissible) {x : ℝ → State} (hx : IsSolution p x)
    (h₀ : x 0 ∈ feasible) {r b : ℝ} (hr : ‖x 0 - dfe p‖ ≤ r)
    (hb : ∀ t ≥ 0, x t ei + J (x t) ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    let d := 2 * r + p.α * b / p.μ
    let f := p.ω * (d + b) + p.ρ * p.μ * b + p.β * b
    ‖x t - dfe p‖ ≤ r + f / k p + d + b := by
  intro d f
  have hK (s : ℝ) (hs : 0 ≤ s) : x s ∈ feasible := hx.mem_feasible hp h₀ hs
  have he (s : ℝ) (hs : 0 ≤ s) : x s ei ≤ b := by linarith only [hb s hs, (region (hK s hs)).1]
  have hj (s : ℝ) (hs : 0 ≤ s) : J (x s) ≤ b := by linarith only [hb s hs, (hK s hs).1 ei]
  have hb₀ := (h₀.1 ei).trans (he 0 le_rfl)
  have hr₀ := (norm_nonneg _).trans hr
  have hd₀ : 0 ≤ d := add_nonneg (by positivity)
    (div_nonneg (mul_nonneg hp.α_pos.le hb₀) hp.μ_pos.le)
  have hf₀ : 0 ≤ f := add_nonneg (add_nonneg (mul_nonneg hp.ω_nonneg (add_nonneg hd₀ hb₀))
    (mul_nonneg (mul_nonneg hp.ρ_nonneg hp.μ_pos.le) hb₀)) (mul_nonneg hp.β_nonneg hb₀)
  have hs₀ : |x 0 si - S0 p| ≤ r := (coord_dist p (x 0) si).trans hr
  have hv₀ : |x 0 vi - V0 p| ≤ r := (coord_dist p (x 0) vi).trans hr
  have hu (s : ℝ) (hs : 0 ≤ s) : U (x s) ≤ d := by
    apply upper_barrier (a := p.μ) (fun z hz => u_deriv (hx z hz)) _ _ hs
    · intro z hz
      dsimp only [d]
      nlinarith only [mul_le_mul_of_nonneg_left (he z hz) hp.α_pos.le,
        mul_div_cancel₀ (p.α * b) hp.μ_pos.ne', mul_nonneg hp.μ_pos.le hr₀]
    · dsimp only [d, U]
      linarith only [(abs_le.mp hs₀).1, (abs_le.mp hv₀).1, (balances hp).2.1, h₀.1 ei,
        div_nonneg (mul_nonneg hp.α_pos.le hb₀) hp.μ_pos.le]
  have hf (s : ℝ) (hs : 0 ≤ s) : load p (x s) ≤ f := by
    apply add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hu s hs) (he s hs))
      hp.ω_nonneg) (mul_le_mul_of_nonneg_left (he s hs) (mul_nonneg hp.ρ_nonneg hp.μ_pos.le)))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (region (hK s hs)).1
      (region (hK s hs)).2.2.2).trans (hj s hs)) hp.β_nonneg
  have hq := div_nonneg hf₀ (k_pos hp).le
  have hs₁ : x t si - S0 p ≤ r := (s_upper hp hx h₀ ht).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (k_pos hp).le) ht))).trans hr)
  have hs₂ : S0 p - x t si ≤ r + f / k p := by
    apply upper_barrier (a := k p) (fun s h => (hasDerivAt_pi.1 (hx s h) si).const_sub (S0 p))
      _ (by linarith only [(abs_le.mp hs₀).1, hq]) ht
    intro s h
    rw [s_rate hp]
    nlinarith only [hf s h, mul_div_cancel₀ f (k_pos hp).ne', mul_nonneg (k_pos hp).le hr₀]
  have hU := hu t ht
  have hU₀ := (region (hK t ht)).1.trans (region (hK t ht)).2.1
  have hE := he t ht
  have hJ := hj t ht
  have hI := (hK t ht).1 ii; have hL := (hK t ht).1 li; have hE₀ := (hK t ht).1 ei
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  simp only [Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two]
  change (‖x t ei - 0‖ ≤ _ ∧ ‖x t ii - 0‖ ≤ _ ∧ ‖x t li - 0‖ ≤ _) ∧
    ‖x t si - S0 p‖ ≤ _ ∧ ‖x t vi - V0 p‖ ≤ _
  simp only [Real.norm_eq_abs, abs_le, sub_zero]
  dsimp only [J, U] at hJ hU hU₀
  have hbal := (balances hp).2.1
  and_intros <;> linarith

public section

/-- **Theorem 2, global stability of the disease-free equilibrium.** For admissible parameters with
`R₀ ≤ 1`, the disease-free equilibrium `P₀` is stable for forward solutions in `Ω` (for every
`η > 0` there is `δ > 0` such that a forward solution starting in `Ω` within `δ` of `P₀` stays
within `η` of `P₀`), and every forward solution starting in `Ω` tends to `P₀`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 3, Theorem 2 and
Appendix B. -/
theorem dfe_globallyStable {p : Params} (hp : p.IsAdmissible) (hR : R0 p ≤ 1) :
    (∀ η > 0, ∃ δ > 0, ∀ x : ℝ → State, IsSolution p x → x 0 ∈ feasible →
      ‖x 0 - dfe p‖ < δ → ∀ t, 0 ≤ t → ‖x t - dfe p‖ < η) ∧
    ∀ x : ℝ → State, IsSolution p x → x 0 ∈ feasible → Tendsto x atTop (𝓝 (dfe p)) := by
  obtain ⟨w⟩ := exists_weights hp hR
  refine ⟨?_, fun _ hx h₀ => attraction hp w hx h₀⟩
  intro η hη
  obtain ⟨B, hB, hb⟩ := infection_bound hp w
  let D := 2 + p.α * B / p.μ
  let F := p.ω * (D + B) + p.ρ * p.μ * B + p.β * B
  let C := 1 + F / k p + D + B
  have hD : 0 < D := add_pos (by norm_num) (div_pos (mul_pos hp.α_pos hB) hp.μ_pos)
  have hF : 0 ≤ F := add_nonneg (add_nonneg (mul_nonneg hp.ω_nonneg (add_pos hD hB).le)
    (mul_nonneg (mul_nonneg hp.ρ_nonneg hp.μ_pos.le) hB.le)) (mul_nonneg hp.β_nonneg hB.le)
  have hC : 0 < C := by dsimp only [C]; linarith [div_nonneg hF (k_pos hp).le]
  refine ⟨η / C, div_pos hη hC, fun x hx h₀ hδ t ht => ?_⟩
  calc
    _ ≤ _ := state_bound hp hx h₀ le_rfl (hb x hx h₀) ht
    _ = ‖x 0 - dfe p‖ * C := by dsimp only [C, F, D]; ring
    _ < η := (lt_div_iff₀ hC).mp hδ

end

end WantedExt.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationWanted
