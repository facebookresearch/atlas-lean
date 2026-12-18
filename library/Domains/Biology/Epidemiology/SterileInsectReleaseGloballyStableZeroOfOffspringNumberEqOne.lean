/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SterileInsectRelease
import MathlibExt.Analysis.ODE.LyapunovStability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global stability of extinction at offspring number one

For solutions in the nonnegative orthant with offspring number one, the weighted population
is nonincreasing. Its limit determines the limits of the
female and aquatic populations through a linear relaxation equation. Positive limits contradict
the strictly negative limiting dissipation. A linear comparison controls the male population
uniformly, and relaxation proves its convergence to zero.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section III-A, Theorem 1.
-/

@[expose] public section

open Filter Topology Real Set

namespace Domains.Biology.Epidemiology.SterileInsectReleaseGloballyStableZeroOfOffspringNumberEqOne

open Domains.Biology.Epidemiology.SterileInsectRelease

private lemma critical_balance {p : Params} (hN : offspringNumber p = 1) :
    (p.βE / p.δF) * (p.ν * p.νE) = p.νE + p.δE := by
  have h := (div_eq_iff (show (p.νE + p.δE) * p.δF ≠ 0 from
    (mul_pos (add_pos p.νE_pos p.δE_pos) p.δF_pos).ne')).mp hN
  rw [div_mul_eq_mul_div, div_eq_iff p.δF_pos.ne']
  simpa only [offspringNumber, one_mul, mul_assoc] using h

private lemma weighted_deriv {p : Params} (hN : offspringNumber p = 1)
    {E M F : ℝ → ℝ} (hs : IsSolution p E M F) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => E t + (p.βE / p.δF) * F t)
      (-(p.βE / p.K) * (E t * F t)) (Ici 0) t := by
  refine ((hs t ht).1.add ((hs t ht).2.2.1.const_mul (p.βE / p.δF))).congr_deriv ?_
  have hb := critical_balance hN
  have hc : (p.βE / p.δF) * p.δF = p.βE := div_mul_cancel₀ _ p.δF_pos.ne'
  dsimp [aquaticField, femaleField]
  calc
    _ = ((p.βE / p.δF) * (p.ν * p.νE) - (p.νE + p.δE)) * E t +
        (p.βE - (p.βE / p.δF) * p.δF) * F t - (p.βE / p.K) * (E t * F t) := by ring
    _ = _ := by rw [hb, hc]; ring

private lemma weighted_antitone {p : Params} (hN : offspringNumber p = 1)
    {E M F : ℝ → ℝ} (hs : IsSolution p E M F) :
    AntitoneOn (fun t => E t + (p.βE / p.δF) * F t) (Ici 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht => (weighted_deriv hN hs ht).continuousWithinAt)
    (fun t ht => (weighted_deriv hN hs (interior_subset ht)).mono interior_subset)
  intro t ht
  have hn := hs t (interior_subset ht)
  rw [neg_mul]
  exact neg_nonpos.mpr (mul_nonneg (div_pos p.βE_pos p.K_pos).le
    (mul_nonneg hn.2.2.2.1 hn.2.2.2.2.2))

private lemma relaxation_within {u w : ℝ → ℝ} {a L : ℝ} (ha : 0 < a)
    (hu : ∀ t, 0 ≤ t → HasDerivWithinAt u (a * (w t - u t)) (Ici 0) t)
    (hw : Tendsto w atTop (𝓝 L)) : Tendsto u atTop (𝓝 L) := by
  have hshift : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_id
  have h := tendsto_of_hasDerivAt_mul_sub ha
    (u := fun t => u (1 + t)) (w := fun t => w (1 + t))
    (fun t ht => HasDerivAt.comp_const_add 1 t ((hu (1 + t) (by linarith)).hasDerivAt
      (Ici_mem_nhds (by linarith)))) (hw.comp hshift)
  have hback : Tendsto (fun t : ℝ => t + (-1)) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) tendsto_id
  exact (h.comp hback).congr fun t => congrArg u (by dsimp; ring)

private lemma population_bound {p : Params} (hN : offspringNumber p = 1)
    {E M F : ℝ → ℝ} (hs : IsSolution p E M F) {t : ℝ} (ht : 0 ≤ t) :
    E t + M t + F t ≤
      ((1 + 1 / (p.βE / p.δF) + (1 - p.ν) * p.νE / p.δM) *
        (1 + p.βE / p.δF) + 1) * (E 0 + M 0 + F 0) := by
  let c := p.βE / p.δF
  let d := (1 - p.ν) * p.νE / p.δM
  let V₀ := E 0 + c * F 0
  have hc : 0 < c := div_pos p.βE_pos p.δF_pos
  have hd : 0 < d := div_pos (mul_pos (sub_pos.mpr p.ν_lt_one) p.νE_pos) p.δM_pos
  have hn₀ := hs 0 le_rfl
  have hV₀ : 0 ≤ V₀ := add_nonneg hn₀.2.2.2.1 (mul_nonneg hc.le hn₀.2.2.2.2.2)
  have hV : ∀ s, 0 ≤ s → E s + c * F s ≤ V₀ :=
    fun s hs' => weighted_antitone hN hs le_rfl hs' hs'
  have hE : ∀ s, 0 ≤ s → E s ≤ V₀ := fun s hs' => by
    have := hV s hs'
    have := mul_nonneg hc.le (hs s hs').2.2.2.2.2
    linarith
  have hF : F t ≤ V₀ / c := (le_div_iff₀ hc).2 (by
    have := hV t ht
    have := (hs t ht).2.2.2.1
    nlinarith)
  have hM : M t ≤ M 0 + d * V₀ := by
    have hcmp := le_exp_mul_of_hasDerivWithinAt_Ici
      (u := fun s => M s - (M 0 + d * V₀))
      (u' := fun s => maleField p (E s) (M s)) (a := p.δM)
      (fun s hs' => ((hs s hs').2.1.sub_const _)) (fun s hs' => by
        have hforce := mul_le_mul_of_nonneg_left (hE s hs')
          (mul_pos (sub_pos.mpr p.ν_lt_one) p.νE_pos).le
        have hcancel : p.δM * d = (1 - p.ν) * p.νE :=
          mul_div_cancel₀ _ p.δM_pos.ne'
        dsimp [maleField]
        nlinarith [mul_nonneg p.δM_pos.le hn₀.2.2.2.2.1]) ht
    have hneg : exp (-p.δM * t) * (M 0 - (M 0 + d * V₀)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by nlinarith)
    linarith
  have hVS : V₀ ≤ (1 + c) * (E 0 + M 0 + F 0) := by
    dsimp [V₀]
    nlinarith [mul_nonneg hc.le hn₀.2.2.2.1, mul_nonneg hc.le hn₀.2.2.2.2.1]
  calc
    E t + M t + F t ≤ (1 + 1 / c + d) * V₀ + M 0 := by
      simp only [one_div]
      rw [div_eq_mul_inv] at hF
      nlinarith [hE t ht]
    _ ≤ (1 + 1 / c + d) * ((1 + c) * (E 0 + M 0 + F 0)) +
        (E 0 + M 0 + F 0) := add_le_add
      (mul_le_mul_of_nonneg_left hVS (by positivity)) (by linarith [hn₀.2.2.2.1, hn₀.2.2.2.2.2])
    _ = _ := by dsimp [c, d]; ring

private lemma attraction {p : Params} (hN : offspringNumber p = 1)
    {E M F : ℝ → ℝ} (hs : IsSolution p E M F) :
    Tendsto E atTop (𝓝 0) ∧ Tendsto M atTop (𝓝 0) ∧ Tendsto F atTop (𝓝 0) := by
  let c := p.βE / p.δF
  let a := p.ν * p.νE
  let b := p.δF + a * c
  let V := fun t => E t + c * F t
  have hc : 0 < c := div_pos p.βE_pos p.δF_pos
  have ha : 0 < a := mul_pos p.ν_pos p.νE_pos
  have hb : 0 < b := add_pos p.δF_pos (mul_pos ha hc)
  have hVnonneg : ∀ t, 0 ≤ t → 0 ≤ V t := fun t ht =>
    add_nonneg (hs t ht).2.2.2.1 (mul_nonneg hc.le (hs t ht).2.2.2.2.2)
  have hanti : Antitone (fun t : ℝ => V (max t 0)) := fun s t hst =>
    weighted_antitone hN hs (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 hst)
  have hbelow : BddBelow (range (fun t : ℝ => V (max t 0))) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact hVnonneg _ (le_max_right _ _)⟩
  let L := ⨅ t : ℝ, V (max t 0)
  have hVL : Tendsto V atTop (𝓝 L) := (tendsto_atTop_ciInf hanti hbelow).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => by simp only [max_eq_left ht])
  have hL : 0 ≤ L := ge_of_tendsto hVL
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => by simpa using hVnonneg t ht)
  have hFL : Tendsto F atTop (𝓝 (a / b * L)) := by
    apply relaxation_within hb (w := fun t => a / b * V t)
    · intro t ht
      refine (hs t ht).2.2.1.congr_deriv ?_
      change a * E t - p.δF * F t = b * (a / b * (E t + c * F t) - F t)
      rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hb.ne']
      dsimp [b]
      ring
    · exact hVL.const_mul (a / b)
  have hEL : Tendsto E atTop (𝓝 (p.δF / b * L)) := by
    have h := hVL.sub (hFL.const_mul c)
    have heq : L - c * (a / b * L) = p.δF / b * L := by
      field_simp [hb.ne']
      dsimp [b]
      ring
    rw [heq] at h
    exact h.congr fun t => by dsimp [V]; ring
  have hzero : L = 0 := by
    by_contra hne
    have hLp : 0 < L := lt_of_le_of_ne hL (Ne.symm hne)
    let q := (p.βE / p.K) * ((p.δF / b * L) * (a / b * L))
    have hq : 0 < q := mul_pos (div_pos p.βE_pos p.K_pos)
      (mul_pos (mul_pos (div_pos p.δF_pos hb) hLp) (mul_pos (div_pos ha hb) hLp))
    have hprod : Tendsto (fun t => (p.βE / p.K) * (E t * F t)) atTop (𝓝 q) :=
      (hEL.mul hFL).const_mul (p.βE / p.K)
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((hprod.eventually (lt_mem_nhds (show q / 2 < q by linarith))).and
        (eventually_ge_atTop (1 : ℝ)))
    have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) (hT T le_rfl).2
    have hcmp : ∀ s, 0 ≤ s → V (T + s) + (q / 2) * s ≤ V T := by
      intro s hs'
      have h := le_exp_mul_of_hasDerivWithinAt_Ici (a := 0)
        (u := fun s => V (T + s) + (q / 2) * s)
        (u' := fun s => -(p.βE / p.K) * (E (T + s) * F (T + s)) + q / 2)
        (fun r hr => by
          have hd := HasDerivAt.comp_const_add T r
            ((weighted_deriv hN hs (show 0 ≤ T + r by linarith)).hasDerivAt
              (Ici_mem_nhds (by linarith)))
          simpa only [V, c, mul_one, id_eq] using
            (hd.fun_add ((hasDerivAt_id r).const_mul (q / 2))).hasDerivWithinAt)
        (fun r hr => by
          have := (hT (T + r) (by linarith)).1
          simp only [zero_mul, neg_mul]
          linarith) hs'
      simpa using h
    have hVT := hVnonneg T hT0.le
    have h := hcmp ((V T + 1) / (q / 2)) (by positivity)
    have hnonneg := hVnonneg (T + (V T + 1) / (q / 2)) (by positivity)
    rw [mul_div_cancel₀ _ (show q / 2 ≠ 0 by positivity)] at h
    linarith
  have hE : Tendsto E atTop (𝓝 0) := by simpa [hzero] using hEL
  have hF : Tendsto F atTop (𝓝 0) := by simpa [hzero] using hFL
  refine ⟨hE, ?_, hF⟩
  apply relaxation_within p.δM_pos
    (w := fun t => ((1 - p.ν) * p.νE / p.δM) * E t)
  · intro t ht
    refine (hs t ht).2.1.congr_deriv ?_
    dsimp [maleField]
    rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ p.δM_pos.ne']
  · simpa using hE.const_mul ((1 - p.ν) * p.νE / p.δM)

/-- **Global stability of extinction at `𝒩 = 1`.** Let `offspringNumber p = 1`. Then the
extinction state is Lyapunov stable for the solutions of the uncontrolled system in the
nonnegative orthant: for every `ε > 0` there is `δ > 0` such that every solution with
`E 0 + M 0 + F 0 < δ` satisfies `E t + M t + F t < ε` for every `t ≥ 0`. Moreover every such
solution tends to the extinction state: `E t`, `M t` and `F t` tend to `0` as `t → ∞`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section III-A, Theorem 1. -/
public theorem globallyStable_zero_of_offspringNumber_eq_one {p : Params}
    (hN : offspringNumber p = 1) :
    (∀ ε > 0, ∃ δ > 0, ∀ E M F : ℝ → ℝ, IsSolution p E M F → E 0 + M 0 + F 0 < δ →
      ∀ t, 0 ≤ t → E t + M t + F t < ε) ∧
    ∀ E M F : ℝ → ℝ, IsSolution p E M F →
      Tendsto E atTop (𝓝 0) ∧ Tendsto M atTop (𝓝 0) ∧ Tendsto F atTop (𝓝 0) := by
  constructor
  · intro ε hε
    let C := (1 + 1 / (p.βE / p.δF) + (1 - p.ν) * p.νE / p.δM) *
      (1 + p.βE / p.δF) + 1
    have hc : 0 < p.βE / p.δF := div_pos p.βE_pos p.δF_pos
    have hd : 0 < (1 - p.ν) * p.νE / p.δM :=
      div_pos (mul_pos (sub_pos.mpr p.ν_lt_one) p.νE_pos) p.δM_pos
    have hC : 0 < C := by dsimp [C]; positivity
    refine ⟨ε / C, div_pos hε hC, fun E M F hs hinit t ht => ?_⟩
    apply lt_of_le_of_lt (population_bound hN hs ht)
    change C * (E 0 + M 0 + F 0) < ε
    have h := (lt_div_iff₀ hC).mp hinit
    simpa only [mul_comm] using h
  · intro E M F hs
    exact attraction hN hs

end Domains.Biology.Epidemiology.SterileInsectReleaseGloballyStableZeroOfOffspringNumberEqOne
