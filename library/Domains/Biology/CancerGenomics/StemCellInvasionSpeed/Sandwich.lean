/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.StemCellInvasionSpeed.Center
public import Domains.Biology.CancerGenomics.StemCellInvasionSpeed.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform convergence of the recentered solution

At a late time move each comparison profile so that its half level nearly matches that
of the solution. The displacement places the slower arc to the right of the initial data
at time zero, and the faster hump far to the left at time one. Opposite sign orders give
bounds on both sides of the center. The freedom to perturb the match removes equality
ambiguities at the half level.
-/

open Set Filter Topology

namespace Domains.Biology.CancerGenomics.StemCellInvasionSpeed

noncomputable section

variable {P : Law} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {m : ℝ → ℝ}
variable {a c R s t z x l r : ℝ} {V : Shot P c} {I : Set ℝ}

private theorem inside (ha : 0 ≤ a) (hx : movingStrip a c s I ∈ 𝓝 (x, t)) : 0 < t := by
  have hc : ContinuousAt (fun z => (x, z)) t := by fun_prop
  have h : ∀ᶠ y in 𝓝 t, (x, y) ∈ movingStrip a c s I := hc.preimage_mem_nhds hx
  obtain ⟨y, hy, hyt⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := Iio t))).and
    eventually_mem_nhdsWithin).exists
  exact (ha.trans hy.1).trans_lt hyt

private theorem sub_order (hu : Evolution P u₀ u) (h : V.Starts) (h₁ : V.u 0 = 1)
    (hr : 0 < r) (hz : V.u r = 0) :
    ∀ᶠ s in atTop, ∀ t, OrderedAt (movingStrip 0 c s (Icc 0 r))
      (fun x t => -(V.wave s x t - u x t)) t := by
  obtain ⟨X, hX⟩ := hu.data.2.2.2.2
  filter_upwards [eventually_gt_atTop X] with s hs
  let S := movingStrip 0 c s (Icc 0 r)
  have range (x t : ℝ) (hx : (x, t) ∈ S) : V.wave s x t ∈ Icc (0 : ℝ) 1 := by
    exact ⟨hz.ge.trans (h.decreasing.antitoneOn hx.2.1 hr.le hx.2.2), h.u_le_one hx.2.1⟩
  have d := hu.wave_difference V s (S := S) (fun _ _ h => h.1)
    (fun _ _ hx => inside le_rfl hx) range
  refine d.neg.moving P.hd P.L.coe_nonneg isClosed_Icc ordConnected_Icc ?_ ?_ ?_
  · intro x y hx _ _ hp
    have hxs : 0 ≤ x - (s + c * 0) := hx.2.1
    have h₀ : u x 0 = 0 := (hu.initial x).trans (hX x (by linarith))
    change 0 < -(V.wave s x 0 - u x 0) at hp
    rw [h₀, sub_zero] at hp
    exact ((neg_pos.mp hp).not_ge (range x 0 hx).1).elim
  · intro x t ht hx
    rw [Shot.wave, hx.unique (isLeast_Icc hr.le), h₁]
    exact neg_nonpos.mpr (sub_nonneg.mpr (hu.range x t ht.le).2)
  · intro y t ht hy
    rw [Shot.wave, hy.unique (isGreatest_Icc hr.le), hz]
    exact neg_nonneg.mpr (sub_nonpos.mpr (hu.range y t ht.le).1)

private theorem ratio (hu : Evolution P u₀ u) (h : V.Starts) (hc : P.speed < c)
    (hp : V.p 0 = 0) (hs : s + c ≤ R)
    (hd : ∀ x ≥ R, P.k * u x 1 ≤ -deriv (fun z => u z 1) x) :
    AntitoneOn (fun x => u x 1 / V.wave s x 1) (Ici R) := by
  have pos (x : ℝ) (hx : R ≤ x) : 0 < V.wave s x 1 :=
    h.positive hc.le hp (sub_nonneg.mpr (by linarith))
  have H (x : ℝ) (hx : R ≤ x) : ∃ d ≤ (0 : ℝ),
      HasDerivAt (fun y => u y 1 / V.wave s y 1) d x := by
    obtain ⟨_, ⟨_, hg, _⟩, _⟩ := hu.equation x 1 zero_lt_one
    have dv : HasDerivAt (fun y => V.wave s y 1) (-V.p (x - (s + c * 1))) x :=
      (V.du _).comp_sub_const x (s + c * 1)
    refine ⟨_, ?_, hg.self_of_nhds.differentiableAt.hasDerivAt.fun_div dv (pos x hx).ne'⟩
    have hb : V.p (x - (s + c * 1)) ≤ P.k * V.wave s x 1 + 0 :=
      h.barrier (by rw [hp, add_zero]; exact (mul_pos P.hk (by linarith [h.1])).le)
        (by rw [max_eq_right (sub_nonpos.mpr hc.le), zero_mul, mul_zero])
        (sub_nonneg.mpr (by linarith)) (pos x hx).le
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right (hd x hx) (pos x hx).le,
      mul_le_mul_of_nonneg_left hb (hu.range x 1 zero_le_one).1]
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x hx => (H x hx).choose_spec.2.continuousAt.continuousWithinAt)
    (fun x hx => (H x (interior_subset hx)).choose_spec.2.differentiableAt.differentiableWithinAt)
    ?_
  intro x hx
  obtain ⟨d, hle, he⟩ := H x (interior_subset hx)
  rwa [he.deriv]

private theorem super_initial (hu : Evolution P u₀ u) (h : V.Starts) (hc : P.speed < c)
    (hp : V.p 0 = 0) :
    ∀ᶠ s in atBot, OrderedAt (movingStrip 1 c s (Ici l))
      (fun x t => V.wave s x t - u x t) 1 := by
  obtain ⟨R, hd⟩ := hu.steep
  have hb : V.u 0 < 1 := (h.2.resolve_right fun e => e.2.ne' hp).1
  obtain ⟨A, ha⟩ := eventually_atBot.mp ((hu.left zero_le_one).eventually_const_lt hb)
  have ht := h.tail (P.speed_pos.trans hc) (fun _ ht => h.positive hc.le hp ht)
  obtain ⟨B, he⟩ := eventually_atTop.mp ((tendsto_nhds_of_tendsto_nhdsWithin ht).eventually_lt_const
    (hu.positive R zero_lt_one))
  filter_upwards [eventually_le_atBot (R - c), eventually_le_atBot (A - c - max B 0)]
    with s hs hs'
  have bound (x : ℝ) (hx : x ≤ R) : V.wave s x 1 ≤ u x 1 := by
    unfold Shot.wave
    rw [mul_one]
    rcases le_total x A with ha' | ha'
    · apply le_trans _ (ha x ha').le
      rcases le_total (x - (s + c)) 0 with h₁ | h₁
      · exact (h.increasing hp).monotoneOn h₁ self_mem_Iic h₁
      · exact h.decreasing.antitoneOn self_mem_Ici h₁ h₁
    · have le : B ≤ x - (s + c) := by linarith [le_max_left B (0 : ℝ)]
      exact (he _ le).le.trans (hu.antitone zero_le_one hx)
  intro x y _ _ hxy hx
  have hRx : R ≤ x := le_of_not_ge fun h => (sub_pos.mp hx).not_ge (bound _ h)
  have hRy := hRx.trans hxy.le
  have pos (z : ℝ) (hz : R ≤ z) : 0 < V.wave s z 1 :=
    h.positive hc.le hp (sub_nonneg.mpr (by linarith))
  have le := ratio hu h hc hp (s := s) (by linarith) hd hRx hRy hxy.le
  exact sub_nonneg.mpr ((div_le_one (pos y hRy)).mp
    (le.trans ((div_le_one (pos x hRx)).mpr (sub_pos.mp hx).le)))

private theorem super_order (hu : Evolution P u₀ u) (h : V.Starts) (hc : P.speed < c)
    (hp : V.p 0 = 0) (hl : l < 0) (hz : V.u l = 0) :
    ∀ᶠ s in atBot, ∀ t, OrderedAt (movingStrip 1 c s (Ici l))
      (fun x t => V.wave s x t - u x t) t := by
  filter_upwards [super_initial (l := l) hu h hc hp] with s hs
  let S := movingStrip 1 c s (Ici l)
  have range (x t : ℝ) (hx : (x, t) ∈ S) : V.wave s x t ∈ Icc (0 : ℝ) 1 := by
    rcases le_total (x - (s + c * t)) 0 with h₁ | h₁
    · have hm := (h.increasing hp).monotoneOn
      exact ⟨hz.ge.trans (hm hl.le h₁ hx.2), (hm h₁ self_mem_Iic h₁).trans h.initial_u⟩
    · exact ⟨(h.positive hc.le hp h₁).le, h.u_le_one h₁⟩
  have d := hu.wave_difference V s (S := S) (fun _ _ h => zero_le_one.trans h.1)
    (fun _ _ hx => inside zero_le_one hx) range
  refine d.moving P.hd P.L.coe_nonneg isClosed_Ici ordConnected_Ici hs ?_ ?_
  · intro x t ht hx
    rw [Shot.wave, hx.unique isLeast_Ici, hz]
    exact sub_nonpos.mpr (hu.range x t (zero_le_one.trans ht.le)).1
  · intro y t _ hy
    obtain ⟨z, hz⟩ := exists_gt (y - (s + c * t))
    exact (hz.not_ge (hy.2 (show z ∈ Ici l from (show l ≤ _ from hy.1).trans hz.le))).elim

private def offset (m : ℝ → ℝ) (c z t δ : ℝ) := m t - c * t - z - δ

private theorem slower (hm : Tendsto (fun t => m t / t) atTop (𝓝 P.speed)) (hc : c < P.speed)
    {Q : ℝ → Prop} (hq : ∀ᶠ s in atTop, Q s) (z : ℝ) :
    ∀ᶠ t in atTop, ∀ δ : ℝ, |δ| < 1 → Q (offset m c z t δ) := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp hq
  have lim := (hm.sub_const c).pos_mul_atTop (sub_pos.mpr hc) (tendsto_id (α := ℝ))
  filter_upwards [lim.eventually (eventually_ge_atTop (a + z + 1)),
    eventually_gt_atTop (0 : ℝ)] with t ht hpos
  rw [id_eq, sub_mul, div_mul_cancel₀ _ hpos.ne'] at ht
  intro δ hδ
  apply ha
  unfold offset
  linarith [(abs_lt.mp hδ).2]

private theorem faster (hm : Tendsto (fun t => m t / t) atTop (𝓝 P.speed)) (hc : P.speed < c)
    {Q : ℝ → Prop} (hq : ∀ᶠ s in atBot, Q s) (z : ℝ) :
    ∀ᶠ t in atTop, ∀ δ : ℝ, |δ| < 1 → Q (offset m c z t δ) := by
  obtain ⟨a, ha⟩ := eventually_atBot.mp hq
  have lim := (hm.const_sub c).pos_mul_atTop (sub_pos.mpr hc) (tendsto_id (α := ℝ))
  filter_upwards [lim.eventually (eventually_ge_atTop (-a - z + 1)),
    eventually_gt_atTop (0 : ℝ)] with t ht hpos
  rw [id_eq, sub_mul, div_mul_cancel₀ _ hpos.ne'] at ht
  intro δ hδ
  apply ha
  unfold offset
  linarith [(abs_lt.mp hδ).1]

private def brackets (V : Shot P c) (u : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (z R σ t : ℝ) : Prop :=
  ∀ x : ℝ, |x| ≤ R →
    (x ≤ 0 → σ * (V.u (x + z) - u (x + m t) t) ≤ 0) ∧
    (0 ≤ x → 0 ≤ σ * (V.u (x + z) - u (x + m t) t))

private theorem match_wave {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : V.Starts) (hR : 0 < R) (hz : R + 1 < z) (he : V.u z = 1 / 2)
    (ht : a ≤ t) (hm : u (m t) t = 1 / 2) (hI : ∀ x : ℝ, |x| ≤ R + 1 → x + z ∈ I)
    (ho : ∀ δ : ℝ, |δ| < 1 → OrderedAt (movingStrip a c (offset m c z t δ) I)
      (fun x τ => σ * (V.wave (offset m c z t δ) x τ - u x τ)) t) :
    brackets V u m z R σ t := by
  let W (x δ : ℝ) := σ * (V.u (x + δ + z) - u (x + m t) t)
  have cross (δ : ℝ) (hd : |δ| < 1) (x y : ℝ) (hx : |x| ≤ R) (hy : |y| ≤ R)
      (hxy : x < y) : 0 < W x δ → 0 ≤ W y δ := by
    have eq (q : ℝ) : q + m t - (offset m c z t δ + c * t) = q + δ + z := by
      unfold offset; ring
    have mem (q : ℝ) (hq : |q| ≤ R) : (q + m t, t) ∈ movingStrip a c (offset m c z t δ) I := by
      refine ⟨ht, ?_⟩
      change q + m t - (offset m c z t δ + c * t) ∈ I
      rw [eq]
      exact hI _ ((abs_add_le _ _).trans (add_le_add hq hd.le))
    have ho' := ho δ hd _ _ (mem x hx) (mem y hy) (add_lt_add_left hxy (m t))
    simpa only [Shot.wave, eq, W] using ho'
  have cont (q : ℝ) : Continuous (W q) := by
    have hv : Continuous V.u := V.continuous.fst
    unfold W
    fun_prop
  have hzero : |(0 : ℝ)| ≤ R := by simpa using hR.le
  have center (q : ℝ) : W 0 q = σ * (V.u (q + z) - V.u z) := by
    simp only [W, zero_add, hm, he]
  have below (δ : ℝ) (hδ : 0 < δ) (hd : δ < 1) : V.u z < V.u (-δ + z) :=
    h.decreasing (show 0 ≤ -δ + z by linarith) (show 0 ≤ z by linarith) (by linarith)
  have above (δ : ℝ) (hδ : 0 < δ) : V.u (δ + z) < V.u z :=
    h.decreasing (show 0 ≤ z by linarith) (show 0 ≤ δ + z by linarith) (by linarith)
  have shift (q k : ℝ) : Tendsto (fun δ : ℝ => W q (k * δ)) (𝓝[>] 0) (𝓝 (W q 0)) := by
    have hh : Continuous (fun δ => W q (k * δ)) := (cont q).comp (by fun_prop)
    simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have small (δ : ℝ) (hδ : 0 < δ) (hd : δ < 1) : |σ * δ| < 1 := by
    rcases hσ with rfl | rfl <;> simpa [abs_of_pos hδ] using hd
  intro x hx
  constructor
  · intro hle
    rcases hle.eq_or_lt with rfl | hlt
    · simp [he, hm]
    have le : W x 0 ≤ 0 := by
      apply le_of_tendsto (shift x σ)
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hd
      have hn : W 0 (σ * δ) < 0 := by
        rw [center]
        rcases hσ with rfl | rfl
        · simpa using sub_neg.mpr (above δ hd.1)
        · simpa using sub_pos.mpr (below δ hd.1 hd.2)
      exact le_of_not_gt fun hp => hn.not_ge (cross _ (small _ hd.1 hd.2) x 0 hx hzero hlt hp)
    simpa only [W, add_zero] using le
  · intro hle
    rcases hle.eq_or_lt with rfl | hlt
    · simp [he, hm]
    have ge : 0 ≤ W x 0 := by
      apply ge_of_tendsto (shift x (-σ))
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hd
      have hp : 0 < W 0 (-σ * δ) := by
        rw [center]
        rcases hσ with rfl | rfl
        · simpa using sub_pos.mpr (below δ hd.1 hd.2)
        · simpa using sub_neg.mpr (above δ hd.1)
      exact cross _ (by rw [neg_mul, abs_neg]; exact small _ hd.1 hd.2) 0 x hzero hx hlt hp
    simpa only [W, add_zero] using ge

private theorem sub_brackets (hu : Evolution P u₀ u) (hm : ∀ t ≥ 0, u (m t) t = 1 / 2)
    (hs : Tendsto (fun t => m t / t) atTop (𝓝 P.speed)) (h : V.Starts)
    (hc : 0 < c) (hl : c < P.speed) (h₁ : V.u 0 = 1)
    (hR : 0 < R) (hz : R + 1 < z) (he : V.u z = 1 / 2) (hp : 0 < V.u (R + 1 + z)) :
    ∀ᶠ t in atTop, brackets V u m z R (-1) t := by
  obtain ⟨r, hr, er⟩ := h.right_zero hc hl
  have le : R + 1 + z ≤ r := by
    by_contra! lt
    exact hp.not_ge ((h.decreasing.antitoneOn hr.le (hr.le.trans lt.le) lt.le).trans er.le)
  filter_upwards [slower hs hl (sub_order hu h h₁ hr er) z, eventually_ge_atTop (0 : ℝ)]
    with t ho ht
  refine match_wave (I := Icc 0 r) (Or.inr rfl) h hR hz he ht (hm _ ht) ?_ ?_
  · intro x hx
    obtain ⟨h₁, h₂⟩ := abs_le.mp hx
    exact ⟨by linarith, by linarith⟩
  · intro δ hd
    simpa only [neg_one_mul] using ho δ hd t

private theorem super_brackets (hu : Evolution P u₀ u) (hm : ∀ t ≥ 0, u (m t) t = 1 / 2)
    (hs : Tendsto (fun t => m t / t) atTop (𝓝 P.speed)) (h : V.Starts)
    (hc : P.speed < c) (hp : V.p 0 = 0) (hR : 0 < R) (hz : R + 1 < z) (he : V.u z = 1 / 2) :
    ∀ᶠ t in atTop, brackets V u m z R 1 t := by
  obtain ⟨l, hl, el⟩ := h.left_zero (P.speed_pos.trans hc) hp
  filter_upwards [faster hs hc (super_order hu h hc hp hl el) z, eventually_ge_atTop (1 : ℝ)]
    with t ho ht
  refine match_wave (I := Ici l) (Or.inl rfl) h hR hz he ht (hm _ (zero_le_one.trans ht)) ?_ ?_
  · intro x hx
    exact show l ≤ x + z by linarith [(abs_le.mp hx).1]
  · intro δ hd
    simpa only [one_mul] using ho δ hd t

private theorem compact_sandwich (hu : Evolution P u₀ u) (hm : ∀ t ≥ 0, u (m t) t = 1 / 2)
    (hs : Tendsto (fun t => m t / t) atTop (𝓝 P.speed)) {U : Shot P P.speed} (hU : Profile U)
    (hA : Approximable U (fun v V => P.speed < v ∧ V.p 0 = 0))
    (hB : Approximable U (fun v V => 0 < v ∧ v < P.speed ∧ V.u 0 = 1))
    (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ x : ℝ, |x| ≤ R → |u (x + m t) t - U.u x| < ε := by
  have hr : 0 < R + 1 := by linarith
  obtain ⟨a, A, y, hA', ⟨ha, hpa⟩, hy, ey, ca⟩ := hA _ hr ε hε
  obtain ⟨b, B, z, hB', ⟨hb, hl, hpb⟩, hz, ez, cb⟩ := hB _ hr _
    (lt_min hε (hU.range (R + 1)).1)
  have pos : 0 < B.u (R + 1 + z) := by
    have e := (abs_lt.mp (cb (R + 1) (abs_of_pos hr).le)).1
    linarith [min_le_right ε (U.u (R + 1))]
  filter_upwards [super_brackets hu hm hs hA' ha hpa hR hy ey,
    sub_brackets hu hm hs hB' hb hl hpb hR hz ez pos] with t at' bt
  intro x hx
  have hx' : |x| ≤ R + 1 := by linarith
  obtain ⟨a₁, a₂⟩ := abs_lt.mp (ca x hx')
  obtain ⟨b₁, b₂⟩ := abs_lt.mp ((cb x hx').trans_le (min_le_left _ _))
  rcases le_total x 0 with h | h
  · exact abs_lt.mpr ⟨by linarith [(at' x hx).1 h], by linarith [(bt x hx).1 h]⟩
  · exact abs_lt.mpr ⟨by linarith [(bt x hx).2 h], by linarith [(at' x hx).2 h]⟩

private theorem uniform {U : Shot P P.speed} (hu : Evolution P u₀ u) (hU : Profile U)
    (hc : ∀ R > 0, ∀ ε > 0, ∀ᶠ t in atTop, ∀ x : ℝ, |x| ≤ R → |u (x + m t) t - U.u x| < ε) :
    ∀ ε > 0, ∀ᶠ t in atTop, ∀ x, |u (x + m t) t - U.u x| < ε := by
  intro ε hε
  have hp := half_pos hε
  obtain ⟨a, ha⟩ := (hU.left.eventually_const_lt (show 1 - ε / 2 < 1 by linarith)).exists
  obtain ⟨b, hb⟩ := (hU.right.eventually_lt_const hp).exists
  let R := max 1 (max (-a) b)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hleft : 1 - ε / 2 < U.u (-R) :=
    ha.trans_le (hU.strictAnti.antitone (neg_le.mp ((le_max_left _ _).trans (le_max_right _ _))))
  have hright : U.u R < ε / 2 :=
    (hU.strictAnti.antitone ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hb
  filter_upwards [hc R hR _ hp, eventually_ge_atTop (0 : ℝ)] with t ht ht₀
  intro x
  by_cases hx : |x| ≤ R
  · exact (ht x hx).trans (half_lt_self hε)
  rw [not_le, lt_abs] at hx
  rcases hx with hx | hx
  · have h₁ : u (x + m t) t ≤ u (R + m t) t := hu.antitone ht₀ (by linarith)
    have h₂ := hU.strictAnti hx
    have h₃ := (abs_lt.mp (ht R (abs_of_pos hR).le)).2
    exact abs_lt.mpr ⟨by linarith [(hu.range (x + m t) t ht₀).1], by linarith [(hU.range x).1]⟩
  · have h₁ : u (-R + m t) t ≤ u (x + m t) t := hu.antitone ht₀ (by linarith)
    have h₂ := hU.strictAnti (show x < -R by linarith)
    have h₃ := (abs_lt.mp (ht (-R) (by rw [abs_neg, abs_of_pos hR]))).1
    exact abs_lt.mpr ⟨by linarith [(hU.range x).2], by linarith [(hu.range (x + m t) t ht₀).2]⟩

/-- Each `Evolution` has a half-level position `m` for `t ≥ 0` with `m(t) / t → P.speed`.
The translates by `m(t)` converge uniformly over the whole line to a centered profile at
that speed as `t → ∞`. -/
public theorem Evolution.converges (hu : Evolution P u₀ u) :
    ∃ U : Shot P P.speed, Profile U ∧ ∃ m : ℝ → ℝ,
      (∀ t ≥ 0, u (m t) t = 1 / 2) ∧ Tendsto (fun t => m t / t) atTop (𝓝 P.speed) ∧
        ∀ ε > 0, ∀ᶠ t in atTop, ∀ x, |u (x + m t) t - U.u x| < ε := by
  obtain ⟨m, hm, hs⟩ := hu.center
  obtain ⟨U, hU, ha⟩ := above_profiles P le_rfl
  obtain ⟨V, hV, hb⟩ := below_profiles P
  have he := Profile.unique P.speed_pos hU hV
  unfold Approximable at hb
  rw [← he] at hb
  exact ⟨U, hU, m, hm, hs, uniform hu hU fun _ hR _ hε =>
    compact_sandwich hu hm hs hU ha hb hR hε⟩

end

end Domains.Biology.CancerGenomics.StemCellInvasionSpeed
