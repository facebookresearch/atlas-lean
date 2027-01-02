/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import MathlibExt.Analysis.Normed.Algebra.OrderedExponential
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import MathlibExt.Analysis.ODE.DiscreteDelay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The HPA axis with distributed delays

`invariant_box_and_equilibria` gives positive invariance of the orthant and the box,
the receptor bound, existence of a constant solution and the scalar equation for the cortisol
level of every such solution. Histories extend to the infinite past.
-/

public section

open Set MeasureTheory
open scoped ContDiff

namespace Domains.Biology.Physiology.HPAAxis

/-- **Delay densities for the HPA axis.** A density on the nonnegative half-line must be
nonnegative, bounded and integrable, with mass one and finite first moment. It must be
piecewise continuous on each compact interval $[0,T]$, meaning continuous there except at
finitely many points. Values at negative lags are unused.

Source: [E. Kaslik and M. Neamţu, *Stability and Hopf bifurcation analysis of a four-dimensional
hypothalamic-pituitary-adrenal axis model with distributed delays*
(§2) (not read; unverified)][kaslikNeamtu2017hpa]. -/
structure DelayKernel where
  /-- **Delay density.** The value at lag $s$ is $h(s)$. -/
  h : ℝ → ℝ
  nonneg : ∀ s ≥ 0, 0 ≤ h s
  bounded : ∃ M, ∀ s ≥ 0, h s ≤ M
  piecewise : ∀ T ≥ 0, NormedSpace.PiecewiseContinuousOn h T
  integrable : IntegrableOn h (Ici 0)
  mass : ∫ s in Ici (0 : ℝ), h s = 1
  mean : IntegrableOn (fun s => s * h s) (Ici 0)

/-- **Distributed delay of an HPA axis signal.** The delay of a real path $x$ at time $t$
with density $h$ is $\int_0^\infty x(t-s)h(s)\,ds$, with $s$ the lag. The Lebesgue integral
is taken to be zero for a nonintegrable integrand. -/
noncomputable def DelayKernel.delay (K : DelayKernel) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ici (0 : ℝ), x (t - s) * K.h s

/-- **Parameters and feedbacks of the HPA axis model.** The production rates $k_i$, loss
rates $w_i$ for $i=1,2,3,4$ and basal receptor production $\xi$ are positive. The delay
densities $h_1,h_2,h_{31},h_{32},h_{34}$ are bounded and piecewise continuous, with unit mass
and finite mean. On $[0,\infty)$ the smooth feedbacks $f_1,f_2$ decrease strictly from one
and remain positive, while $f_3$ increases strictly from zero and stays below one.

Source: [E. Kaslik and M. Neamţu, *Stability and Hopf bifurcation analysis of a four-dimensional
hypothalamic-pituitary-adrenal axis model with distributed delays*
(§2) (not read; unverified)][kaslikNeamtu2017hpa]. -/
structure AxisModel where
  /-- **CRH production.** The production coefficient $k_1$. -/
  k₁ : ℝ
  /-- **ACTH production.** The production coefficient $k_2$. -/
  k₂ : ℝ
  /-- **Cortisol production.** The production coefficient $k_3$. -/
  k₃ : ℝ
  /-- **Receptor production.** The production coefficient $k_4$. -/
  k₄ : ℝ
  /-- **CRH clearance.** The loss rate $w_1$. -/
  w₁ : ℝ
  /-- **ACTH clearance.** The loss rate $w_2$. -/
  w₂ : ℝ
  /-- **Cortisol clearance.** The loss rate $w_3$. -/
  w₃ : ℝ
  /-- **Receptor loss.** The loss rate $w_4$. -/
  w₄ : ℝ
  /-- **Basal receptor production.** The positive offset $\xi$. -/
  ξ : ℝ
  hk₁ : 0 < k₁
  hk₂ : 0 < k₂
  hk₃ : 0 < k₃
  hk₄ : 0 < k₄
  hw₁ : 0 < w₁
  hw₂ : 0 < w₂
  hw₃ : 0 < w₃
  hw₄ : 0 < w₄
  hξ : 0 < ξ
  /-- **CRH delay.** The density $h_1$ for the input to ACTH production. -/
  h₁ : DelayKernel
  /-- **ACTH delay.** The density $h_2$ for the input to cortisol production. -/
  h₂ : DelayKernel
  /-- **Cortisol delay in CRH feedback.** The density $h_{31}$. -/
  h₃₁ : DelayKernel
  /-- **Cortisol delay in ACTH feedback.** The density $h_{32}$. -/
  h₃₂ : DelayKernel
  /-- **Cortisol delay in receptor feedback.** The density $h_{34}$. -/
  h₃₄ : DelayKernel
  /-- **CRH feedback.** The decreasing response $f_1$. -/
  f₁ : ℝ → ℝ
  /-- **ACTH feedback.** The decreasing response $f_2$. -/
  f₂ : ℝ → ℝ
  /-- **Receptor feedback.** The increasing response $f_3$. -/
  f₃ : ℝ → ℝ
  smooth₁ : ContDiffOn ℝ ∞ f₁ (Ici 0)
  smooth₂ : ContDiffOn ℝ ∞ f₂ (Ici 0)
  smooth₃ : ContDiffOn ℝ ∞ f₃ (Ici 0)
  anti₁ : StrictAntiOn f₁ (Ici 0)
  anti₂ : StrictAntiOn f₂ (Ici 0)
  mono₃ : StrictMonoOn f₃ (Ici 0)
  range₁ : MapsTo f₁ (Ici 0) (Ioc 0 1)
  range₂ : MapsTo f₂ (Ici 0) (Ioc 0 1)
  range₃ : MapsTo f₃ (Ici 0) (Ico 0 1)
  zero₁ : f₁ 0 = 1
  zero₂ : f₂ 0 = 1
  zero₃ : f₃ 0 = 0

/-- **Solutions of the distributed-delay HPA axis model.** Through time $T$, the CRH, ACTH,
cortisol and receptor paths $x,y,z,r$ are continuous on $(-\infty,T]$, with bounded
nonnegative histories on $(-\infty,0]$. Write $D_i$ for the distributed delay with density
$h_i$. The feedbacks are specified only on $[0,\infty)$. To evaluate the equations on real
paths without assuming positivity, put $F_i(v)=f_i(\max\{0,v\})$. For $0\le t<T$ the
right derivatives satisfy

$$
\begin{aligned}
x'&=k_1 F_1(D_{31}z)-w_1 x,\\
y'&=k_2 F_2(r D_{32}z)D_1 x-w_2 y,\\
z'&=k_3 D_2 y-w_3 z,\\
r'&=k_4(\xi+F_3(r D_{34}z))-w_4 r.
\end{aligned}
$$

Source: [E. Kaslik and M. Neamţu, *Stability and Hopf bifurcation analysis of a four-dimensional
hypothalamic-pituitary-adrenal axis model with distributed delays*
(§2) (not read; unverified)][kaslikNeamtu2017hpa]. -/
structure IsSolution (p : AxisModel) (T : ℝ) (x y z r : ℝ → ℝ) : Prop where
  cx : ContinuousOn x (Iic T)
  cy : ContinuousOn y (Iic T)
  cz : ContinuousOn z (Iic T)
  cr : ContinuousOn r (Iic T)
  history : ∀ t ≤ 0, 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ 0 ≤ r t
  bounded : ∃ M, ∀ t ≤ 0, x t ≤ M ∧ y t ≤ M ∧ z t ≤ M ∧ r t ≤ M
  dx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x
    (p.k₁ * p.f₁ (max 0 (p.h₃₁.delay z t)) - p.w₁ * x t) (Ici t) t
  dy : ∀ t ∈ Ico 0 T, HasDerivWithinAt y
    (p.k₂ * p.f₂ (max 0 (r t * p.h₃₂.delay z t)) * p.h₁.delay x t - p.w₂ * y t) (Ici t) t
  dz : ∀ t ∈ Ico 0 T, HasDerivWithinAt z (p.k₃ * p.h₂.delay y t - p.w₃ * z t) (Ici t) t
  dr : ∀ t ∈ Ico 0 T, HasDerivWithinAt r
    (p.k₄ * (p.ξ + p.f₃ (max 0 (r t * p.h₃₄.delay z t))) - p.w₄ * r t) (Ici t) t

/-- **Cortisol ceiling in the HPA axis model.** For positive production rates $k_i$ and loss
rates $w_i$, the cortisol ceiling is $L_3=k_1 k_2 k_3/(w_1 w_2 w_3)$. -/
noncomputable def AxisModel.cortisolBound (p : AxisModel) : ℝ :=
  p.k₃ * (p.k₂ * (p.k₁ / p.w₁) / p.w₂) / p.w₃

/-- **Box of hormone and receptor levels in the HPA axis model.** The CRH, ACTH, cortisol
and receptor levels belong to the closed box with lower corner zero and upper corner
$(k_1/w_1,k_1k_2/(w_1w_2),L_3,(\xi+1)k_4/w_4)$, where $L_3=k_1 k_2 k_3/(w_1 w_2 w_3)$.
Here $k_i,w_i$ are production and loss rates and $\xi$ is basal receptor production. -/
def InBox (p : AxisModel) (x y z r : ℝ) : Prop :=
  x ∈ Icc 0 (p.k₁ / p.w₁) ∧ y ∈ Icc 0 (p.k₂ * (p.k₁ / p.w₁) / p.w₂) ∧
    z ∈ Icc 0 p.cortisolBound ∧ r ∈ Icc 0 (p.k₄ * (p.ξ + 1) / p.w₄)

/-- **Equilibrium of the distributed-delay HPA axis model.** An equilibrium is a constant
solution through every positive time, with the same constant history on the entire negative
half-line. The four levels in order are CRH, ACTH, cortisol and receptor availability. -/
def IsEquilibrium (p : AxisModel) (a b c d : ℝ) : Prop :=
  ∀ T > 0, IsSolution p T (fun _ => a) (fun _ => b) (fun _ => c) (fun _ => d)

private theorem delay_nonneg (K : DelayKernel) {x : ℝ → ℝ} {t : ℝ} (hx : ∀ s ≤ t, 0 ≤ x s) :
    0 ≤ K.delay x t :=
  setIntegral_nonneg measurableSet_Ici fun _ hs =>
    mul_nonneg (hx _ (sub_le_self _ hs)) (K.nonneg _ hs)

private theorem delay_le (K : DelayKernel) {x : ℝ → ℝ} {t B : ℝ} (hx : ∀ s ≤ t, x s ∈ Icc 0 B) :
    K.delay x t ≤ B := by
  calc
    K.delay x t ≤ ∫ s in Ici (0 : ℝ), B * K.h s := by
      refine integral_mono_of_nonneg ?_ (K.integrable.const_mul B) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
        exact mul_nonneg (hx _ (sub_le_self _ hs)).1 (K.nonneg _ hs)
      · filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
        exact mul_le_mul_of_nonneg_right (hx _ (sub_le_self _ hs)).2 (K.nonneg _ hs)
    _ = B := by rw [integral_const_mul, K.mass, mul_one]

private theorem delay_const (K : DelayKernel) (a t : ℝ) : K.delay (fun _ => a) t = a := by
  rw [DelayKernel.delay, integral_const_mul, K.mass, mul_one]

open MathlibExt.Analysis.ODE.DiscreteDelay (nonneg_of_hasDerivWithinAt_eq_mul_add)

private theorem lower {x A : ℝ → ℝ} {w T : ℝ} (hc : ContinuousOn x (Iic T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (A t - w * x t) (Ici t) t)
    (hA : ∀ t ∈ Ico 0 T, 0 ≤ A t) (h₀ : ∀ t ≤ 0, 0 ≤ x t) : ∀ t ≤ T, 0 ≤ x t := by
  intro t ht
  rcases le_total t 0 with h | h
  · exact h₀ t h
  refine nonneg_of_hasDerivWithinAt_eq_mul_add (c := fun _ => -w) continuous_const
    (hc.mono Icc_subset_Iic_self) ?_ hA (h₀ 0 le_rfl) t ⟨h, ht⟩
  intro s hs
  simpa only [neg_mul, add_comm, sub_eq_add_neg] using hd s hs

private theorem upper {x A : ℝ → ℝ} {w T B : ℝ} (hc : ContinuousOn x (Iic T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (A t - w * x t) (Ici t) t)
    (hA : ∀ t ∈ Ico 0 T, A t ≤ w * B) (h₀ : x 0 ≤ B) : ∀ t ∈ Icc 0 T, x t ≤ B := by
  intro t ht
  apply sub_nonneg.mp
  refine nonneg_of_hasDerivWithinAt_eq_mul_add (u := fun s => B - x s) (c := fun _ => -w)
    (A := fun s => w * B - A s) continuous_const
    (continuousOn_const.sub (hc.mono Icc_subset_Iic_self))
    ?_ (fun s hs => sub_nonneg.mpr (hA s hs)) (sub_nonneg.mpr h₀) t ht
  intro s hs
  rw [show -w * (B - x s) + (w * B - A s) = -(A s - w * x s) by ring]
  exact HasDerivWithinAt.const_sub B (hd s hs)

private theorem invariance {p : AxisModel} {T : ℝ} {x y z r : ℝ → ℝ} (h : IsSolution p T x y z r)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ 0 ≤ r t) ∧
    ((∀ s ≤ 0, InBox p (x s) (y s) (z s) (r s)) → InBox p (x t) (y t) (z t) (r t)) ∧
    (p.k₄ * (p.ξ + 1) / p.w₄ ≤ 1 → r 0 ≤ 1 → r t ∈ Icc 0 1) := by
  have h₁ (s : ℝ) := p.range₁ (le_max_left 0 (p.h₃₁.delay z s))
  have h₂ (s : ℝ) := p.range₂ (le_max_left 0 (r s * p.h₃₂.delay z s))
  have h₃ (s : ℝ) := p.range₃ (le_max_left 0 (r s * p.h₃₄.delay z s))
  have hx := lower h.cx h.dx (fun s _ =>
    mul_nonneg p.hk₁.le (h₁ s).1.le) (fun s hs => (h.history s hs).1)
  have hy := lower h.cy h.dy (fun s hs =>
    mul_nonneg (mul_nonneg p.hk₂.le (h₂ s).1.le)
      (delay_nonneg p.h₁ fun u hu => hx u (hu.trans hs.2.le))) (fun s hs => (h.history s hs).2.1)
  have hz := lower h.cz h.dz (fun _ hs =>
    mul_nonneg p.hk₃.le (delay_nonneg p.h₂ fun u hu => hy u (hu.trans hs.2.le)))
    (fun s hs => (h.history s hs).2.2.1)
  have hr := lower h.cr h.dr (fun s _ =>
    mul_nonneg p.hk₄.le (add_nonneg p.hξ.le (h₃ s).1)) (fun s hs => (h.history s hs).2.2.2)
  have hgr : ∀ B, p.k₄ * (p.ξ + 1) / p.w₄ ≤ B → r 0 ≤ B → r t ≤ B := by
    intro B hB h₀
    refine upper h.cr h.dr (fun s _ => ?_) h₀ t ht
    rw [mul_comm p.w₄]
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_right (h₃ s).2.le _) p.hk₄.le)
      ((div_le_iff₀ p.hw₄).mp hB)
  refine ⟨⟨hx t ht.2, hy t ht.2, hz t ht.2, hr t ht.2⟩, ?_,
    fun hB h₀ => ⟨hr t ht.2, hgr _ hB h₀⟩⟩
  intro hbox
  have h₀ := hbox 0 le_rfl
  have bx : ∀ s ≤ T, x s ∈ Icc 0 (p.k₁ / p.w₁) := by
    intro s hs
    rcases le_total s 0 with hneg | hpos
    · exact (hbox s hneg).1
    refine ⟨hx s hs, upper h.cx h.dx (fun u _ => ?_) h₀.1.2 s ⟨hpos, hs⟩⟩
    rw [mul_div_cancel₀ _ p.hw₁.ne']
    exact mul_le_of_le_one_right p.hk₁.le (h₁ u).2
  have by' : ∀ s ≤ T, y s ∈ Icc 0 (p.k₂ * (p.k₁ / p.w₁) / p.w₂) := by
    intro s hs
    rcases le_total s 0 with hneg | hpos
    · exact (hbox s hneg).2.1
    refine ⟨hy s hs, upper h.cy h.dy (fun u hu => ?_) h₀.2.1.2 s ⟨hpos, hs⟩⟩
    rw [mul_div_cancel₀ _ p.hw₂.ne']
    exact mul_le_mul (mul_le_of_le_one_right p.hk₂.le (h₂ u).2)
      (delay_le p.h₁ fun v hv => bx v (hv.trans hu.2.le))
      (delay_nonneg p.h₁ fun v hv => hx v (hv.trans hu.2.le)) p.hk₂.le
  refine ⟨bx t ht.2, by' t ht.2, ⟨hz t ht.2, ?_⟩, hr t ht.2, hgr _ le_rfl h₀.2.2.2.2⟩
  refine upper h.cz h.dz (fun _ hu => ?_) h₀.2.2.1.2 t ht
  rw [AxisModel.cortisolBound, mul_div_cancel₀ _ p.hw₃.ne']
  exact mul_le_mul_of_nonneg_left (delay_le p.h₂ fun v hv => by' v (hv.trans hu.2.le)) p.hk₃.le

private theorem equilibrium_iff (p : AxisModel) (a b c d : ℝ) :
    IsEquilibrium p a b c d ↔ (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d) ∧
      p.k₁ * p.f₁ c = p.w₁ * a ∧ p.k₂ * p.f₂ (d * c) * a = p.w₂ * b ∧
      p.k₃ * b = p.w₃ * c ∧ p.k₄ * (p.ξ + p.f₃ (d * c)) = p.w₄ * d := by
  constructor
  · intro he
    have h := he 1 one_pos
    have ht : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, one_pos⟩
    have zero {v A : ℝ} (hd : HasDerivWithinAt (fun _ : ℝ => v) A (Ici 0) 0) : A = 0 :=
      (uniqueDiffWithinAt_Ici 0).eq_deriv _ hd (hasDerivWithinAt_const _ _ _)
    have hn := h.history 0 le_rfl
    refine ⟨hn, ?_⟩
    simpa only [delay_const, max_eq_right hn.2.2.1,
      max_eq_right (mul_nonneg hn.2.2.2 hn.2.2.1), sub_eq_zero] using
      And.intro (zero (h.dx 0 ht)) (And.intro (zero (h.dy 0 ht))
        (And.intro (zero (h.dz 0 ht)) (zero (h.dr 0 ht))))
  · rintro ⟨hn, ha, hb, hc, hd⟩ T _
    refine ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const,
      fun _ _ => hn, ⟨max (max a b) (max c d), fun _ _ => by simp⟩, ?_, ?_, ?_, ?_⟩
    all_goals
      intro t _
      simp only [delay_const, max_eq_right hn.2.2.1,
        max_eq_right (mul_nonneg hn.2.2.2 hn.2.2.1), ha, hb, hc, hd, sub_self]
      exact hasDerivWithinAt_const _ _ _

private theorem bound_pos (p : AxisModel) : 0 < p.cortisolBound :=
  div_pos (mul_pos p.hk₃ (div_pos (mul_pos p.hk₂ (div_pos p.hk₁ p.hw₁)) p.hw₂)) p.hw₃

private theorem exists_equilibrium (p : AxisModel) : ∃ a b c d, IsEquilibrium p a b c d := by
  let R := p.k₄ * (p.ξ + 1) / p.w₄
  let K := Icc 0 p.cortisolBound ×ˢ Icc 0 R
  let F : ℝ × ℝ → ℝ × ℝ := fun q =>
    (p.cortisolBound * p.f₁ q.1 * p.f₂ (q.2 * q.1), p.k₄ * (p.ξ + p.f₃ (q.2 * q.1)) / p.w₄)
  have hmul : MapsTo (fun q : ℝ × ℝ => q.2 * q.1) K (Ici 0) :=
    fun _ hq => mul_nonneg hq.2.1 hq.1.1
  have hcont : ContinuousOn F K := by
    have hu := p.smooth₁.continuousOn.comp continuousOn_fst
      (show MapsTo Prod.fst K (Ici 0) from fun _ hq => hq.1.1)
    have hv := p.smooth₂.continuousOn.comp (continuousOn_snd.mul continuousOn_fst) hmul
    have hw := p.smooth₃.continuousOn.comp (continuousOn_snd.mul continuousOn_fst) hmul
    exact ((continuousOn_const.mul hu).mul hv).prodMk
      ((continuousOn_const.mul (continuousOn_const.add hw)).div_const _)
  have hmap : MapsTo F K K := by
    intro q hq
    have h₁ := p.range₁ hq.1.1
    have h₂ := p.range₂ (hmul hq)
    have h₃ := p.range₃ (hmul hq)
    have hp := mul_pos (bound_pos p) h₁.1
    exact ⟨⟨(mul_pos hp h₂.1).le, (mul_le_of_le_one_right hp.le h₂.2).trans
      (mul_le_of_le_one_right (bound_pos p).le h₁.2)⟩,
      div_nonneg (mul_nonneg p.hk₄.le (add_nonneg p.hξ.le h₃.1)) p.hw₄.le,
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right h₃.2.le _)
        p.hk₄.le) p.hw₄.le⟩
  have hne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, (bound_pos p).le⟩, le_rfl,
    div_nonneg (mul_nonneg p.hk₄.le (add_nonneg p.hξ.le zero_le_one)) p.hw₄.le⟩
  obtain ⟨⟨c, d⟩, hq, he⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc _ _).prod (convex_Icc _ _)) hne hcont hmap
  have hc : p.cortisolBound * p.f₁ c * p.f₂ (d * c) = c := congrArg Prod.fst he
  have hd : p.k₄ * (p.ξ + p.f₃ (d * c)) / p.w₄ = d := congrArg Prod.snd he
  let a := p.k₁ * p.f₁ c / p.w₁
  let b := p.k₂ * p.f₂ (d * c) * a / p.w₂
  have ha : 0 < a := div_pos (mul_pos p.hk₁ (p.range₁ hq.1.1).1) p.hw₁
  have hb : 0 < b := div_pos (mul_pos (mul_pos p.hk₂ (p.range₂ (hmul hq)).1) ha) p.hw₂
  refine ⟨a, b, c, d, (equilibrium_iff p a b c d).mpr
    ⟨⟨ha.le, hb.le, hq.1.1, hq.2.1⟩, (mul_div_cancel₀ _ p.hw₁.ne').symm,
      (mul_div_cancel₀ _ p.hw₂.ne').symm, ?_, ?_⟩⟩
  · rw [mul_comm p.w₃, ← div_eq_iff p.hw₃.ne']
    convert hc using 1
    unfold b a AxisModel.cortisolBound
    ring
  · rw [mul_comm p.w₄]
    exact (div_eq_iff p.hw₄.ne').mp hd

/-- **Invariant box and equilibria of the four-dimensional HPA axis model.** For a model
with positive rates and basal production, smooth monotone feedbacks and five distributed
delays as in `AxisModel`, all solutions with bounded continuous nonnegative histories stay
nonnegative. They stay in `InBox` if their entire histories lie there. The receptor stays
in $[0,1]$ if it starts there and $(\xi+1)k_4/w_4\le 1$.

An equilibrium exists. Each equilibrium lies in the box. Its cortisol level $c$ lies in
$(0,L_3]$, where $L_3=k_1k_2k_3/(w_1w_2w_3)$. The ratio $c/(L_3 f_1(c))$ belongs to the image
of $f_2$ on the nonnegative half-line. With $u$ its inverse image there, the CRH, ACTH and
receptor levels are $k_1f_1(c)/w_1$, $w_3c/k_3$ and $u/c$, and
$(k_4/w_4)(\xi+f_3(u))=u/c$.

Source: [E. Kaslik and M. Neamţu, *Stability and Hopf bifurcation analysis of a four-dimensional
hypothalamic-pituitary-adrenal axis model with distributed delays*
(§§2–3) (not read; unverified)][kaslikNeamtu2017hpa]. -/
theorem invariant_box_and_equilibria (p : AxisModel) :
    (∀ (T : ℝ) (x y z r : ℝ → ℝ), IsSolution p T x y z r → ∀ t ∈ Icc 0 T,
      (0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ 0 ≤ r t) ∧
      ((∀ s ≤ 0, InBox p (x s) (y s) (z s) (r s)) → InBox p (x t) (y t) (z t) (r t)) ∧
      (p.k₄ * (p.ξ + 1) / p.w₄ ≤ 1 → r 0 ≤ 1 → r t ∈ Icc 0 1)) ∧
    (∃ a b c d, IsEquilibrium p a b c d) ∧
    ∀ a b c d, IsEquilibrium p a b c d →
      let q := c / (p.cortisolBound * p.f₁ c)
      let u := Function.invFunOn p.f₂ (Ici 0) q
      InBox p a b c d ∧ 0 < c ∧ q ∈ p.f₂ '' Ici 0 ∧
        a = p.k₁ / p.w₁ * p.f₁ c ∧ b = p.w₃ * c / p.k₃ ∧ d = u / c ∧
        p.k₄ / p.w₄ * (p.ξ + p.f₃ u) = u / c := by
  refine ⟨fun _ _ _ _ _ h _ ht => invariance h ht, exists_equilibrium p, ?_⟩
  intro a b c d he q u
  obtain ⟨⟨ha₀, hb₀, hc, hd⟩, ha, hb, hcz, hdr⟩ := (equilibrium_iff p a b c d).mp he
  have h₁ := p.range₁ hc
  have hdc := mul_nonneg hd hc
  have h₂ := p.range₂ hdc
  have h₃ := p.range₃ hdc
  have ea : a = p.k₁ / p.w₁ * p.f₁ c := by
    rw [div_mul_eq_mul_div, eq_div_iff p.hw₁.ne', mul_comm a, ha]
  have eb : b = p.w₃ * c / p.k₃ := by rw [eq_div_iff p.hk₃.ne', mul_comm b, hcz]
  have ec : c = p.cortisolBound * p.f₁ c * p.f₂ (d * c) := by
    have e : c = p.k₃ * b / p.w₃ := by rw [eq_div_iff p.hw₃.ne', mul_comm c, hcz]
    have f : b = p.k₂ * p.f₂ (d * c) * a / p.w₂ := by
      rw [eq_div_iff p.hw₂.ne', mul_comm b, hb]
    refine e.trans ?_
    rw [f, ea, AxisModel.cortisolBound]
    ring
  have hp := mul_pos (bound_pos p) h₁.1
  have hc' : 0 < c := ec.symm ▸ mul_pos hp h₂.1
  have eq : q = p.f₂ (d * c) := (div_eq_iff hp.ne').mpr (ec.trans (mul_comm _ _))
  have eu : u = d * c := by
    unfold u
    rw [eq]
    exact p.anti₂.injOn.leftInvOn_invFunOn hdc
  have ed : d = u / c := by rw [eu, mul_div_cancel_right₀ _ hc'.ne']
  have er : p.k₄ / p.w₄ * (p.ξ + p.f₃ u) = u / c := by
    rw [← ed, eu, div_mul_eq_mul_div, div_eq_iff p.hw₄.ne', mul_comm d p.w₄, hdr]
  refine ⟨?_, hc', ⟨d * c, hdc, eq.symm⟩, ea, eb, ed, er⟩
  have ha' := div_pos p.hk₁ p.hw₁
  have hb' : b ≤ p.k₂ * (p.k₁ / p.w₁) / p.w₂ := by
    rw [le_div_iff₀ p.hw₂, mul_comm b, ← hb, ea]
    exact mul_le_mul (mul_le_of_le_one_right p.hk₂.le h₂.2)
      (mul_le_of_le_one_right ha'.le h₁.2) (mul_pos ha' h₁.1).le p.hk₂.le
  refine ⟨⟨ha₀, ea.le.trans (mul_le_of_le_one_right ha'.le h₁.2)⟩, ⟨hb₀, hb'⟩,
    ⟨hc, ec.le.trans ((mul_le_of_le_one_right hp.le h₂.2).trans
      (mul_le_of_le_one_right (bound_pos p).le h₁.2))⟩, hd, ?_⟩
  rw [le_div_iff₀ p.hw₄, mul_comm d, ← hdr]
  exact mul_le_mul_of_nonneg_left (add_le_add_right h₃.2.le _) p.hk₄.le

end Domains.Biology.Physiology.HPAAxis
