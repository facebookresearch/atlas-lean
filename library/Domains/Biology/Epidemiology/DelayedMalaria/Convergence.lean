/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.DelayedMalaria.Barrier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Tightening the eventual bounds on infection -/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace Domains.Biology.Epidemiology.DelayedMalaria.Parameters

variable {p : Parameters} {h x : ℝ → State}

/-- Along a solution with `R₀ > 1`, let `t ≥ 0` and `q ≥ 0`. If vector prevalence at
`t - τ` is at most `qY` and the infected host count at `t` is at least `rX`, then the right
derivative of that count is at most `hostRate q r` at the shifted host total. If at `t` the
infected host count is at most `qX` and vector prevalence is at least `rY`, then the right
derivative of prevalence is at most `prevalenceRate q r` at the current recruitment per vector. -/
theorem Solution.upper_rates (hx : p.Solution h x) (hr : 1 < p.R₀) {t q r : ℝ}
    (ht : 0 ≤ t) (hq : 0 ≤ q) :
    (fraction (x (t - p.τ)) ≤ q * p.Y → r * p.X ≤ x t 1 →
      p.field (x t) (x (t - p.τ)) 1 ≤ p.hostRate q r (p.shifted x t)) ∧
    (x t 1 ≤ q * p.X → r * p.Y ≤ fraction (x t) →
      p.k * x t 1 * (1 - fraction (x t)) - p.a / total (x t) * fraction (x t) ≤
        p.prevalenceRate q r (p.a / total (x t))) := by
  obtain ⟨hx', _, hy, _⟩ := p.balance hr
  have ht' := (neg_nonpos.mpr p.hτ).trans ht
  constructor
  · intro hv hu
    change p.hostFlow _ - p.m * x t 1 ≤ _
    unfold hostRate hostFlow shifted
    apply sub_le_sub _ (mul_le_mul_of_nonneg_left hu p.hm.le)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv p.hc.le)
      ((hx.admissible (t - p.τ) (by linarith)).1 0)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg p.hc.le (mul_nonneg hq hy.le)))
  · intro hu hv
    unfold prevalenceRate
    apply sub_le_sub _ (mul_le_mul_of_nonneg_left hv (div_pos p.ha (hx.admissible _ ht').2).le)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu p.hk.le)
      (sub_nonneg.mpr (hx.fraction_mem ht').2)).trans (mul_le_mul_of_nonneg_left
        (sub_le_sub le_rfl hv) (mul_nonneg p.hk.le (mul_nonneg hq hx'.le)))

-- A right derivative with strictly positive limiting lower bound below L drives f above L.
private lemma push_up {f f' g : ℝ → ℝ} {L G : ℝ} (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici t) t)
    (hg : Tendsto g atTop (𝓝 G)) (hG : 0 < G)
    (h : ∀ᶠ t in atTop, f t ≤ L → g t ≤ f' t) : ∀ᶠ t in atTop, L ≤ f t := by
  obtain ⟨k, hk, hk'⟩ := exists_between hG
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((eventually_ge_atTop 0).and
    ((hg.eventually_const_lt hk').and h))
  have ha₀ := (ha a le_rfl).1
  have hit : ∃ s ≥ a, L ≤ f s := by
    by_contra! hlt
    obtain ⟨t, ht⟩ := exists_gt (max a (a + (L - f a) / k))
    obtain ⟨hat, hgt⟩ := max_lt_iff.mp ht
    have hl : f a + (t - a) * k ≤ f t := by
      refine image_le_of_deriv_right_le_deriv_boundary (f := fun s => f a + (s - a) * k)
        (f' := fun _ => k) (by fun_prop) ?_ (by simp) (hc.mono fun _ hs => ha₀.trans hs.1)
        (fun s hs => hd s (ha₀.trans hs.1)) ?_ (right_mem_Icc.mpr hat.le)
      · intro s _
        simpa only [one_mul] using ((((hasDerivAt_id' s).sub_const a).mul_const k).const_add
          (f a)).hasDerivWithinAt
      · intro s hs
        exact (ha s hs.1).2.1.le.trans ((ha s hs.1).2.2 (hlt s hs.1).le)
    have := (div_lt_iff₀ hk).mp (show (L - f a) / k < t - a by linarith)
    linarith [hlt t hat.le]
  obtain ⟨s, hs, hfs⟩ := hit
  filter_upwards [eventually_ge_atTop s] with t ht
  refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ => L) (f' := fun _ => 0)
    (B := f) (a := s) continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _) hfs
    (hc.mono fun _ hz => ha₀.trans (hs.trans hz.1))
    (fun z hz => hd z (ha₀.trans (hs.trans hz.1))) ?_ (right_mem_Icc.mpr ht)
  intro z hz he
  have hh := (ha z (hs.trans hz.1)).2
  exact (hk.trans hh.1).trans_le (hh.2 he.ge)

private lemma push_down {f f' g : ℝ → ℝ} {L G : ℝ} (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici t) t)
    (hg : Tendsto g atTop (𝓝 G)) (hG : G < 0)
    (h : ∀ᶠ t in atTop, L ≤ f t → f' t ≤ g t) : ∀ᶠ t in atTop, f t ≤ L := by
  simpa only [Pi.neg_apply, neg_le_neg_iff] using
    push_up (f := -f) (f' := -f') (L := -L) hc.neg (fun t ht => (hd t ht).neg) hg.neg
      (neg_pos.mpr hG) (h.mono fun _ ht hf => neg_le_neg (ht (neg_le_neg_iff.mp hf)))

private def lower (p : Parameters) (x : ℝ → State) : Set ℝ :=
  {q | ∀ᶠ t in atTop, q * p.X ≤ x t 1 ∧ q * p.Y ≤ fraction (x t)}

private def upper (p : Parameters) (x : ℝ → State) : Set ℝ :=
  {q | ∀ᶠ t in atTop, x t 1 ≤ q * p.X ∧ fraction (x t) ≤ q * p.Y}

private lemma rate_limits (hx : p.Solution h x) (q r : ℝ) :
    Tendsto (fun t => p.hostRate q r (p.shifted x t)) atTop (𝓝 (p.hostRate q r p.H)) ∧
    Tendsto (fun t => p.prevalenceRate q r (p.a / total (x t))) atTop
      (𝓝 (p.prevalenceRate q r p.n)) :=
  ⟨((hx.limits.2.1.sub_const _).const_mul _).sub_const _,
    (hx.limits.2.2.mul_const _).const_sub _⟩

private lemma improve_lower (hx : p.Solution h x) (hr : 1 < p.R₀) {q r : ℝ} (hq : 0 ≤ q)
    (h : q ∈ p.lower x) (he : 0 < p.hostRate q r p.H) (hf : 0 < p.prevalenceRate q r p.n) :
    r ∈ p.lower x := by
  have sub := Ici_subset_Ici.mpr (neg_nonpos.mpr p.hτ)
  have hd : Tendsto (fun t => t - p.τ) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  obtain ⟨h₁, h₂⟩ := rate_limits hx q r
  refine (push_up (L := r * p.X) (hx.coord 1 sub) (fun _ ht => hx.rate 1 ht) h₁ he ?_).and
    (push_up (L := r * p.Y) (hx.fraction_continuous.mono sub) (fun _ ht => hx.fraction_rate ht)
      h₂ hf ?_)
  · filter_upwards [eventually_ge_atTop 0, hd.eventually h] with t ht hh
    exact (hx.lower_rates hr ht hq).1 hh.2
  · filter_upwards [eventually_ge_atTop 0, h] with t ht hh
    exact (hx.lower_rates hr ht hq).2 hh.1

private lemma improve_upper (hx : p.Solution h x) (hr : 1 < p.R₀) {q r : ℝ} (hq : 0 ≤ q)
    (h : q ∈ p.upper x) (he : p.hostRate q r p.H < 0) (hf : p.prevalenceRate q r p.n < 0) :
    r ∈ p.upper x := by
  have sub := Ici_subset_Ici.mpr (neg_nonpos.mpr p.hτ)
  have hd : Tendsto (fun t => t - p.τ) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  obtain ⟨h₁, h₂⟩ := rate_limits hx q r
  refine (push_down (L := r * p.X) (hx.coord 1 sub) (fun _ ht => hx.rate 1 ht) h₁ he ?_).and
    (push_down (L := r * p.Y) (hx.fraction_continuous.mono sub) (fun _ ht => hx.fraction_rate ht)
      h₂ hf ?_)
  · filter_upwards [eventually_ge_atTop 0, hd.eventually h] with t ht hh
    exact (hx.upper_rates hr ht hq).1 hh.2
  · filter_upwards [eventually_ge_atTop 0, h] with t ht hh
    exact (hx.upper_rates hr ht hq).2 hh.1

private lemma upper_exists (hx : p.Solution h x) (hr : 1 < p.R₀) :
    (p.upper x).Nonempty := by
  obtain ⟨hX, _, hY, _⟩ := p.balance hr
  refine ⟨max ((p.H + 1) / p.X) (1 / p.Y), ?_⟩
  change ∀ᶠ t in atTop, _
  filter_upwards [eventually_ge_atTop 0, hx.limits.2.1.eventually_lt_const
    (show p.H < p.H + 1 by linarith)] with t ht h
  have h₀ := (hx.admissible (t - p.τ) (by linarith)).1 0
  have h₁ := (hx.fraction_mem ((neg_nonpos.mpr p.hτ).trans ht)).2
  exact ⟨((le_add_of_nonneg_left h₀).trans h.le).trans ((div_le_iff₀ hX).mp (le_max_left _ _)),
    h₁.trans ((div_le_iff₀ hY).mp (le_max_right _ _))⟩

private lemma optimal (hx : p.Solution h x) (hr : 1 < p.R₀) (hi : 0 < h 0 1) :
    1 ≤ sSup (p.lower x) ∧ sInf (p.upper x) ≤ 1 := by
  obtain ⟨hX, _, hY, _⟩ := p.balance hr
  obtain ⟨w, hw, hw'⟩ := hx.lower_start hr hi
  have hn : (p.lower x).Nonempty := ⟨w, hw'⟩
  obtain ⟨W, hW⟩ := upper_exists hx hr
  have hub : (p.upper x).Nonempty := ⟨W, hW⟩
  have order {a b : ℝ} (ha : a ∈ p.lower x) (hb : b ∈ p.upper x) : a ≤ b := by
    change ∀ᶠ t in atTop, a * p.X ≤ x t 1 ∧ a * p.Y ≤ fraction (x t) at ha
    change ∀ᶠ t in atTop, x t 1 ≤ b * p.X ∧ fraction (x t) ≤ b * p.Y at hb
    obtain ⟨_, ⟨h₁, _⟩, h₂, _⟩ := (ha.and hb).exists
    exact (mul_le_mul_iff_left₀ hX).mp (h₁.trans h₂)
  have hL : BddAbove (p.lower x) := ⟨W, fun _ h => order h hW⟩
  have hU : BddBelow (p.upper x) := ⟨w, fun _ h => order hw' h⟩
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  constructor
  · let q := sSup (p.lower x)
    have hq : 0 < q := hw.trans_le (le_csSup hL hw')
    by_contra! h
    change q < 1 at h
    have e : 0 < p.hostRate q q p.H := by
      rw [(diagonal_rates hr q).1]
      exact mul_pos (mul_pos hq (sub_pos.mpr h)) (mul_pos (mul_pos p.hc hX) hY)
    have f : 0 < p.prevalenceRate q q p.n := by
      rw [(diagonal_rates hr q).2]
      exact mul_pos (mul_pos hq (sub_pos.mpr h)) (mul_pos (mul_pos p.hk hX) hY)
    have he : ContinuousAt (fun ε => p.hostRate (q - ε) (q + ε) p.H) 0 := by
      unfold hostRate; fun_prop
    have hf : ContinuousAt (fun ε => p.prevalenceRate (q - ε) (q + ε) p.n) 0 := by
      unfold prevalenceRate; fun_prop
    obtain ⟨ε, hε, hε', he', hf'⟩ := (eventually_mem_nhdsWithin.and
      ((ht.eventually_lt_const hq).and (((he.tendsto.comp ht).eventually_const_lt
        (by simpa using e : 0 < p.hostRate (q - 0) (q + 0) p.H)).and
        ((hf.tendsto.comp ht).eventually_const_lt
          (by simpa using f : 0 < p.prevalenceRate (q - 0) (q + 0) p.n))))).exists
    change 0 < ε at hε
    obtain ⟨s, hs, hs'⟩ := exists_lt_of_lt_csSup hn (show q - ε < q by linarith)
    have hl : q - ε ∈ p.lower x := by
      apply Filter.Eventually.mono hs
      exact fun _ h => ⟨(mul_le_mul_of_nonneg_right hs'.le hX.le).trans h.1,
        (mul_le_mul_of_nonneg_right hs'.le hY.le).trans h.2⟩
    exact (not_le.mpr (lt_add_of_pos_right q hε))
      (le_csSup hL (improve_lower hx hr (sub_nonneg.mpr hε'.le) hl he' hf'))
  · let q := sInf (p.upper x)
    by_contra! h
    change 1 < q at h
    have hq := zero_lt_one.trans h
    have e : p.hostRate q q p.H < 0 := by
      rw [(diagonal_rates hr q).1]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hq (sub_neg.mpr h))
        (mul_pos (mul_pos p.hc hX) hY)
    have f : p.prevalenceRate q q p.n < 0 := by
      rw [(diagonal_rates hr q).2]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hq (sub_neg.mpr h))
        (mul_pos (mul_pos p.hk hX) hY)
    have he : ContinuousAt (fun ε => p.hostRate (q + ε) (q - ε) p.H) 0 := by
      unfold hostRate; fun_prop
    have hf : ContinuousAt (fun ε => p.prevalenceRate (q + ε) (q - ε) p.n) 0 := by
      unfold prevalenceRate; fun_prop
    obtain ⟨ε, hε, he', hf'⟩ := (eventually_mem_nhdsWithin.and
      (((he.tendsto.comp ht).eventually_lt_const
        (by simpa using e : p.hostRate (q + 0) (q - 0) p.H < 0)).and
        ((hf.tendsto.comp ht).eventually_lt_const
          (by simpa using f : p.prevalenceRate (q + 0) (q - 0) p.n < 0)))).exists
    change 0 < ε at hε
    obtain ⟨s, hs, hs'⟩ := exists_lt_of_csInf_lt hub (show q < q + ε by linarith)
    have hl : q + ε ∈ p.upper x := by
      apply Filter.Eventually.mono hs
      exact fun _ h => ⟨h.1.trans (mul_le_mul_of_nonneg_right hs'.le hX.le),
        h.2.trans (mul_le_mul_of_nonneg_right hs'.le hY.le)⟩
    exact (not_le.mpr (sub_lt_self q hε))
      (csInf_le hU (improve_upper hx hr (add_pos hq hε).le hl he' hf'))

private lemma squeeze_coordinate (hx : p.Solution h x) (hr : 1 < p.R₀) (hi : 0 < h 0 1)
    {f : ℝ → ℝ} {D : ℝ} (hD : 0 < D)
    (hl : ∀ q ∈ p.lower x, ∀ᶠ t in atTop, q * D ≤ f t)
    (hu : ∀ q ∈ p.upper x, ∀ᶠ t in atTop, f t ≤ q * D) : Tendsto f atTop (𝓝 D) := by
  obtain ⟨h₁, h₂⟩ := optimal hx hr hi
  obtain ⟨s, _, hs⟩ := hx.lower_start hr hi
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨q, hq, hq'⟩ := exists_lt_of_lt_csSup (show (p.lower x).Nonempty from ⟨s, hs⟩)
      (((div_lt_one hD).mpr hb).trans_le h₁)
    exact (hl q hq).mono fun _ ht => ((div_lt_iff₀ hD).mp hq').trans_le ht
  · intro b hb
    obtain ⟨q, hq, hq'⟩ := exists_lt_of_csInf_lt (upper_exists hx hr)
      (h₂.trans_lt ((one_lt_div hD).mpr hb))
    exact (hu q hq).mono fun _ ht => ht.trans_lt ((lt_div_iff₀ hD).mp hq')

/-- If `R₀ > 1` and the initial infected host count is positive, all four coordinates
converge to the endemic state. This strengthening of weak persistence is derived here. -/
theorem Solution.tendsto_endemic (hx : p.Solution h x) (hr : 1 < p.R₀) (hi : 0 < h 0 1) :
    Tendsto x atTop (𝓝 p.endemic) := by
  obtain ⟨hX, _, hY, _⟩ := p.balance hr
  have hu : Tendsto (fun t => x t 1) atTop (𝓝 p.X) :=
    squeeze_coordinate hx hr hi hX (fun _ hs => Filter.Eventually.mono hs fun _ h => h.1)
      (fun _ hs => Filter.Eventually.mono hs fun _ h => h.1)
  have hv : Tendsto (fun t => fraction (x t)) atTop (𝓝 p.Y) :=
    squeeze_coordinate hx hr hi hY (fun _ hs => Filter.Eventually.mono hs fun _ h => h.2)
      (fun _ hs => Filter.Eventually.mono hs fun _ h => h.2)
  have h₃ : Tendsto (fun t => x t 3) atTop (𝓝 (p.K * p.Y)) := by
    refine (hx.limits.1.mul hv).congr' ?_
    filter_upwards [eventually_ge_atTop (-p.τ)] with t ht
    exact mul_div_cancel₀ _ (hx.admissible t ht).2.ne'
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · refine ((hx.limits.2.1.sub hu).comp (tendsto_atTop_add_const_right _ p.τ tendsto_id)).congr ?_
    intro t
    simp [shifted]
  · exact hu
  · change Tendsto (fun t => x t 2) atTop (𝓝 (p.K * (1 - p.Y)))
    rw [mul_sub, mul_one]
    exact (hx.limits.1.sub h₃).congr fun _ => add_sub_cancel_right _ _
  · exact h₃

end Domains.Biology.Epidemiology.DelayedMalaria.Parameters
