/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.DelayedMalaria.Dynamics
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lower barriers for the two infection coordinates -/

@[expose] public section

noncomputable section

open Filter Real Set Topology MathlibExt.Analysis.ODE.DiscreteDelay

namespace Domains.Biology.Epidemiology.DelayedMalaria.Parameters

variable {p : Parameters} {h x : ℝ → State}

private lemma stays_pos {f g : ℝ → ℝ} {a t r : ℝ} (hc : ContinuousOn f (Icc a t))
    (hd : ∀ s ∈ Ico a t, HasDerivWithinAt f (g s - r * f s) (Ici s) s)
    (hg : ∀ s ∈ Ico a t, 0 ≤ g s) (ha : 0 < f a) (ht : a ≤ t) : 0 < f t := by
  let z (s : ℝ) := f a * exp (-(r * (s - a)))
  have hz (s : ℝ) : HasDerivAt z (-(r * z s)) s := by
    convert! ((((hasDerivAt_id' s).sub_const a).const_mul r).neg.exp.const_mul (f a)) using 1
    simp only [Pi.neg_apply, z]
    ring
  have he (s) (hs : s ∈ Ico a t) :
      HasDerivWithinAt (f - z) (-r * (f - z) s + g s) (Ici s) s := by
    convert! (hd s hs).sub (hz s).hasDerivWithinAt using 1
    simp only [Pi.sub_apply]
    ring
  have h₁ := nonneg_of_hasDerivWithinAt_eq_mul_add (c := fun _ => -r) continuous_const
    (hc.sub (fun s _ => (hz s).continuousAt.continuousWithinAt)) he hg
    (by simp [z]) t (right_mem_Icc.mpr ht)
  exact (mul_pos ha (exp_pos _)).trans_le (sub_nonneg.mp h₁)

private lemma rising {f : ℝ → ℝ} {t d : ℝ} (hd : HasDerivWithinAt f d (Ici t) t)
    (h : 0 < d) : ∀ᶠ s in 𝓝[>] t, f t < f s := by
  have he := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono t (show Ioi t ⊆ Ici t \ {t} from fun _ hs => ⟨le_of_lt hs, ne_of_gt hs⟩))
  filter_upwards [he.eventually_const_lt h, self_mem_nhdsWithin] with s hg (hs : t < s)
  rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hs), zero_mul] at hg
  exact sub_pos.mp hg

private lemma infected_pos (hx : p.Solution h x) (hi : 0 < h 0 1) :
    ∀ᶠ t in atTop, 0 < x t 1 ∧ 0 < fraction (x t) := by
  rw [← hx.initial] at hi
  have hτ := neg_nonpos.mpr p.hτ
  have hs : ∃ s ≥ 0, 0 < x s 3 := by
    rcases ((hx.admissible 0 hτ).1 3).eq_or_lt with h₃ | h₃
    · have hp : 0 < x 0 2 := by simpa [total, ← h₃] using (hx.admissible 0 hτ).2
      have hd : 0 < p.field (x 0) (x (0 - p.τ)) 3 := by
        change 0 < p.k * x 0 1 * x 0 2 - p.n * x 0 3
        rw [← h₃, mul_zero, sub_zero]
        exact mul_pos (mul_pos p.hk hi) hp
      obtain ⟨s, hs, hg⟩ := (eventually_mem_nhdsWithin.and (rising (hx.rate 3 le_rfl) hd)).exists
      exact ⟨s, le_of_lt hs, h₃.trans_lt hg⟩
    · exact ⟨0, le_rfl, h₃⟩
  obtain ⟨s, hs, hs'⟩ := hs
  filter_upwards [eventually_ge_atTop s] with t ht
  refine ⟨stays_pos (g := fun z => p.hostFlow (x (z - p.τ))) (r := p.m)
    (hx.coord 1 (fun _ hz => hτ.trans hz.1)) (fun _ hz => hx.rate 1 hz.1) ?_ hi (hs.trans ht),
    div_pos (stays_pos (g := fun z => p.vectorFlow (x z)) (r := p.n)
      (hx.coord 3 (fun _ hz => (hτ.trans hs).trans hz.1))
      (fun _ hz => hx.rate 3 (hs.trans hz.1)) ?_ hs' ht) (hx.admissible t (by linarith)).2⟩
  · intro z hz
    have hg : -p.τ ≤ z - p.τ := by linarith [hz.1]
    exact mul_nonneg (mul_nonneg p.hc.le (hx.fraction_mem hg).1) ((hx.admissible _ hg).1 0)
  · intro z hz
    have hp := (hx.admissible z ((hτ.trans hs).trans hz.1)).1
    exact mul_nonneg (mul_nonneg p.hk.le (hp 1)) (hp 2)

/-- Host infection rate at `rX`, with delayed prevalence `qY` and shifted host total `T`. -/
def hostRate (p : Parameters) (q r T : ℝ) : ℝ :=
  p.c * (q * p.Y) * (T - r * p.X) - p.m * (r * p.X)

/-- Vector prevalence rate at `rY`, with `qX` infected hosts and recruitment per vector `G`. -/
def prevalenceRate (p : Parameters) (q r G : ℝ) : ℝ :=
  p.k * (q * p.X) * (1 - r * p.Y) - G * (r * p.Y)

/-- For `R₀ > 1`, both rates at scale `q` factor through `q(1-q)` when the shifted host
total and recruitment per vector have their equilibrium values `H` and `n`. -/
theorem diagonal_rates (hr : 1 < p.R₀) (q : ℝ) :
    p.hostRate q q p.H = q * (1 - q) * (p.c * p.X * p.Y) ∧
    p.prevalenceRate q q p.n = q * (1 - q) * (p.k * p.X * p.Y) := by
  obtain ⟨_, _, _, _, e, f⟩ := p.balance hr
  unfold hostRate prevalenceRate
  constructor
  · linear_combination q * e
  · linear_combination q * f

/-- Along a solution with `R₀ > 1`, let `t ≥ 0` and `q ≥ 0`. If vector prevalence at
`t - τ` is at least `qY` and the infected host count at `t` is at most `rX`, then the right
derivative of that count is at least `hostRate q r` at the shifted host total. If at `t` the
infected host count is at least `qX` and vector prevalence is at most `rY`, then the right
derivative of prevalence is at least `prevalenceRate q r` at the current recruitment per vector. -/
theorem Solution.lower_rates (hx : p.Solution h x) (hr : 1 < p.R₀) {t q r : ℝ}
    (ht : 0 ≤ t) (hq : 0 ≤ q) :
    (q * p.Y ≤ fraction (x (t - p.τ)) → x t 1 ≤ r * p.X →
      p.hostRate q r (p.shifted x t) ≤ p.field (x t) (x (t - p.τ)) 1) ∧
    (q * p.X ≤ x t 1 → fraction (x t) ≤ r * p.Y →
      p.prevalenceRate q r (p.a / total (x t)) ≤
        p.k * x t 1 * (1 - fraction (x t)) - p.a / total (x t) * fraction (x t)) := by
  obtain ⟨hx', _, hy, _⟩ := p.balance hr
  have ht' := (neg_nonpos.mpr p.hτ).trans ht
  constructor
  · intro hv hu
    change _ ≤ p.hostFlow _ - p.m * x t 1
    unfold hostRate hostFlow shifted
    apply sub_le_sub _ (mul_le_mul_of_nonneg_left hu p.hm.le)
    exact (mul_le_mul_of_nonneg_left (show x (t - p.τ) 0 + x t 1 - r * p.X ≤ x (t - p.τ) 0 by
      linarith) (mul_nonneg p.hc.le (mul_nonneg hq hy.le))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv p.hc.le)
          ((hx.admissible _ (by linarith)).1 0))
  · intro hu hv
    unfold prevalenceRate
    apply sub_le_sub _ (mul_le_mul_of_nonneg_left hv (div_pos p.ha (hx.admissible _ ht').2).le)
    exact (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hv)
      (mul_nonneg p.hk.le (mul_nonneg hq hx'.le))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu p.hk.le)
          (sub_nonneg.mpr (hx.fraction_mem ht').2))

private lemma maintain {f : ℝ → ℝ} {t d a : ℝ} (hd : HasDerivWithinAt f d (Ici t) t)
    (hf : a ≤ f t) (hs : f t = a → 0 < d) : ∀ᶠ s in 𝓝[>] t, a ≤ f s := by
  rcases hf.eq_or_lt with he | he
  · exact (rising hd (hs he.symm)).mono fun _ hv => he.le.trans hv.le
  · exact ((hd.continuousWithinAt.mono Ioi_subset_Ici_self).tendsto.eventually_const_lt he).mono
      fun _ h => h.le

/-- For `R₀ > 1` and `q ≥ 0`, the lower bounds `qX` on infected hosts and `qY` on vector
prevalence persist from time `a ≥ 0` if they hold on `[a - τ, a]` and both lower face rates
at scale `q` are strictly positive at every time from `a` onward. -/
theorem Solution.lower_barrier (hx : p.Solution h x) (hr : 1 < p.R₀) {q a : ℝ}
    (ha : 0 ≤ a) (hq : 0 ≤ q)
    (init : ∀ s ∈ Icc (a - p.τ) a, q * p.X ≤ x s 1 ∧ q * p.Y ≤ fraction (x s))
    (hs : ∀ s ≥ a, 0 < p.hostRate q q (p.shifted x s) ∧
      0 < p.prevalenceRate q q (p.a / total (x s))) :
    ∀ t ≥ a, q * p.X ≤ x t 1 ∧ q * p.Y ≤ fraction (x t) := by
  intro t ht
  let S := {s | q * p.X ≤ x s 1 ∧ q * p.Y ≤ fraction (x s)}
  have sub : Icc a t ⊆ Ici (-p.τ) := fun _ hz => ((neg_nonpos.mpr p.hτ).trans ha).trans hz.1
  have closed : IsClosed (S ∩ Icc a t) := by
    have h₁ := isClosed_Icc.isClosed_le (continuousOn_const (c := q * p.X)) (hx.coord 1 sub)
    have h₂ := isClosed_Icc.isClosed_le (continuousOn_const (c := q * p.Y))
      (hx.fraction_continuous.mono sub)
    convert h₁.inter h₂ using 1
    ext s
    simp only [S, mem_ofPred_eq, mem_inter_iff]
    tauto
  apply closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    (init a ⟨sub_le_self _ p.hτ, le_rfl⟩) _ (right_mem_Icc.mpr ht)
  intro s hs' prev
  obtain ⟨hu, hv⟩ := show s ∈ S from prev (right_mem_Icc.mpr hs'.1)
  have lag : q * p.Y ≤ fraction (x (s - p.τ)) := by
    rcases le_total (s - p.τ) a with h | h
    · exact (init _ ⟨by linarith [hs'.1], h⟩).2
    · exact (prev ⟨h, sub_le_self _ p.hτ⟩).2
  have ht' := ha.trans hs'.1
  have hb := hx.lower_rates (r := q) hr ht' hq
  have hh := hs s hs'.1
  exact (maintain (hx.rate 1 ht') hu (fun he => hh.1.trans_le (hb.1 lag he.le))).and
    (maintain (hx.fraction_rate ht') hv (fun he => hh.2.trans_le (hb.2 hu he.le)))

/-- For positive initial host infection and `R₀ > 1`, both infection coordinates eventually
stay above a common positive multiple of their endemic levels. -/
theorem Solution.lower_start (hx : p.Solution h x) (hr : 1 < p.R₀) (hi : 0 < h 0 1) :
    ∃ q > 0, ∀ᶠ t in atTop, q * p.X ≤ x t 1 ∧ q * p.Y ≤ fraction (x t) := by
  obtain ⟨hX, _, hY, _, e, f⟩ := p.balance hr
  have hp := infected_pos hx hi
  have hu : Tendsto (fun t => p.c * p.Y * (p.shifted x t - p.X / 2) - p.m * p.X)
      atTop (𝓝 (p.c * p.Y * (p.H - p.X / 2) - p.m * p.X)) :=
    ((hx.limits.2.1.sub_const _).const_mul _).sub_const _
  have hv : Tendsto (fun t => p.k * p.X * (1 - p.Y / 2) - p.a / total (x t) * p.Y)
      atTop (𝓝 (p.k * p.X * (1 - p.Y / 2) - p.n * p.Y)) :=
    (hx.limits.2.2.mul_const _).const_sub _
  have h₁ := hu.eventually_const_lt (show 0 < p.c * p.Y * (p.H - p.X / 2) - p.m * p.X by
    linarith only [e, mul_pos (mul_pos p.hc hX) hY])
  have h₂ := hv.eventually_const_lt (show 0 < p.k * p.X * (1 - p.Y / 2) - p.n * p.Y by
    linarith only [f, mul_pos (mul_pos p.hk hX) hY])
  obtain ⟨A, hA⟩ := eventually_atTop.mp ((eventually_ge_atTop 0).and (hp.and (h₁.and h₂)))
  let a := A + p.τ
  have hA₀ := (hA A le_rfl).1
  have ha : A ≤ a := le_add_of_nonneg_right p.hτ
  have sub : Icc A a ⊆ Ici (-p.τ) := fun _ ht => ((neg_nonpos.mpr p.hτ).trans hA₀).trans ht.1
  obtain ⟨s, hs, hs'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha) (hx.coord 1 sub)
  obtain ⟨z, hz, hz'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha)
    (hx.fraction_continuous.mono sub)
  let q := min (1 / 2 : ℝ) (min (x s 1 / p.X) (fraction (x z) / p.Y))
  have hq : 0 < q := lt_min (by norm_num) (lt_min (div_pos (hA s hs.1).2.1.1 hX)
    (div_pos (hA z hz.1).2.1.2 hY))
  have hq' : q ≤ 1 / 2 := min_le_left _ _
  refine ⟨q, hq, eventually_atTop.mpr ⟨a, hx.lower_barrier hr (hA₀.trans ha) hq.le ?_ ?_⟩⟩
  · intro t ht
    rw [show a - p.τ = A from add_sub_cancel_right _ _] at ht
    exact ⟨((le_div_iff₀ hX).mp ((min_le_right _ _).trans (min_le_left _ _))).trans (hs' ht),
      ((le_div_iff₀ hY).mp ((min_le_right _ _).trans (min_le_right _ _))).trans (hz' ht)⟩
  · intro t ht
    obtain ⟨h₃, h₄⟩ := (hA t (ha.trans ht)).2.2
    unfold hostRate prevalenceRate
    constructor
    · linarith only [mul_pos hq h₃, mul_nonneg (mul_pos (mul_pos (mul_pos p.hc hX) hY) hq).le
        (sub_nonneg.mpr hq')]
    · linarith only [mul_pos hq h₄, mul_nonneg (mul_pos (mul_pos (mul_pos p.hk hX) hY) hq).le
        (sub_nonneg.mpr hq')]

end Domains.Biology.Epidemiology.DelayedMalaria.Parameters
