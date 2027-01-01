/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.ScalarLinearForcing

/-!
# Stability threshold for the tumour-free periodic solution

Each segment starts just after a pulse and ends just before the next one. Compare the
solution to the reference at the same phase. The additive jump cancels in the difference.
-/

@[expose] public section

noncomputable section

namespace PulsedThreshold

open Set Filter Real
open scoped Topology

/-- A real pair $(x,y)$ of CTL concentration and tumour population, with the maximum
of the coordinate distances. Nonnegativity is imposed on trajectories. -/
abbrev Point := ℝ × ℝ

/-- Positive real parameters $s,\rho,\alpha,c_1,d_1,r,b,c_2,\tau,\mu_1$ of the pulsed CTL
model, in order. We write $a,c,d,h,T,D$ for $\alpha,c_1,d_1,c_2,\tau,\mu_1$. -/
structure Model where
  /-- Basal CTL influx. -/
  s : ℝ
  /-- Maximum recruitment rate. -/
  rho : ℝ
  /-- Half-saturation constant. -/
  a : ℝ
  /-- CTL loss rate from interaction. -/
  c : ℝ
  /-- Natural CTL loss rate. -/
  d : ℝ
  /-- Intrinsic tumour growth rate. -/
  r : ℝ
  /-- Reciprocal carrying capacity. -/
  b : ℝ
  /-- Tumour cell killing rate. -/
  h : ℝ
  /-- Time between pulses. -/
  T : ℝ
  /-- Additive CTL pulse size. -/
  dose : ℝ
  /-- All parameters are strictly positive. -/
  pos : 0 < s ∧ 0 < rho ∧ 0 < a ∧ 0 < c ∧ 0 < d ∧ 0 < r ∧ 0 < b ∧ 0 < h ∧ 0 < T ∧ 0 < dose

namespace Model

variable (m : Model)

/-- The vector field between pulses at $(x,y)$ is
$(s+\rho xy/(a+y)-cxy-dx, ry(1-by)-hxy)$. The quotient is zero at $y=-a$,
outside the nonnegative quadrant used for trajectories. -/
def field (z : Point) : Point :=
  (m.s + m.rho * z.1 * z.2 / (m.a + z.2) - m.c * z.1 * z.2 - m.d * z.1,
   m.r * z.2 * (1 - m.b * z.2) - m.h * z.1 * z.2)

/-- The profile $(s/d+D e^{-dt}/(1-e^{-dT}),0)$ at elapsed time $t$. On $[0,T]$ this
runs from the post-pulse state at zero to the pre-pulse state at $T$. -/
def profile (t : ℝ) : Point :=
  (m.s / m.d + m.dose / (1 - exp (-m.d * m.T)) * exp (-m.d * t), 0)

/-- The critical pulse size $(rd-hs)T/h$, which need not be positive. -/
def critical : ℝ := (m.r * m.d - m.h * m.s) * m.T / m.h

/-- On each segment $n\ge0$ the state is nonnegative and solves the model ODE on
$[0,T]$, with one-sided derivatives at the endpoints. The next segment starts at the
previous endpoint plus $(D,0)$. No values outside these phase intervals are tested. -/
def orbit (u : ℕ → ℝ → Point) : Prop :=
  (∀ n, ∀ t ∈ Icc (0 : ℝ) m.T, HasDerivWithinAt (u n) (m.field (u n t)) (Icc 0 m.T) t ∧
    0 ≤ (u n t).1 ∧ 0 ≤ (u n t).2) ∧
  ∀ n, u (n + 1) 0 = ((u n m.T).1 + m.dose, (u n m.T).2)

/-- Lyapunov stability: for each positive tolerance, every nonnegative trajectory
starting sufficiently near the post-pulse profile stays within that tolerance of the
profile at matching phases, including both sides of each pulse. -/
def stable : Prop := ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u, m.orbit u →
  dist (u 0 0) (m.profile 0) < δ → ∀ n t, t ∈ Icc 0 m.T → dist (u n t) (m.profile t) < ε

/-- For every sufficiently close post-pulse start, convergence to the tumour-free profile
is uniform in the phase of a period. -/
def attracting : Prop := ∃ δ > (0 : ℝ), ∀ u, m.orbit u → dist (u 0 0) (m.profile 0) < δ →
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc 0 m.T, dist (u n t) (m.profile t) < ε

private def Segment (v : ℝ → Point) (T : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt v (m.field (v t)) (Icc 0 T) t ∧
    0 ≤ (v t).1 ∧ 0 ≤ (v t).2

private lemma time_pos : 0 < m.T := m.pos.2.2.2.2.2.2.2.2.1

-- Comparison with a prescribed exponent, without dividing by the solution.
private lemma exp_bound {T : ℝ} {f H : ℝ → ℝ} (h0 : H 0 = 0)
    (hd : ∀ t ∈ Icc 0 T, ∃ p q : ℝ, HasDerivWithinAt f p (Icc 0 T) t ∧
      HasDerivAt H q t ∧ p ≤ q * f t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    f t ≤ f 0 * exp (H t) := by
  let g := fun s => f s * exp (-H s)
  have hg (s) (hs : s ∈ Icc 0 T) :
      ∃ k ≤ (0 : ℝ), HasDerivWithinAt g k (Icc 0 T) s := by
    obtain ⟨p, q, hp, hq, h⟩ := hd s hs
    refine ⟨_, ?_, hp.mul hq.neg.exp.hasDerivWithinAt⟩
    change p * exp (-H s) + f s * (exp (-H s) * -q) ≤ 0
    linarith only [mul_le_mul_of_nonneg_right h (exp_pos (-H s)).le]
  have ha : AntitoneOn g (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun s hs => (hg s hs).choose_spec.2.continuousWithinAt
    · exact fun s hs => ((hg s (interior_subset hs)).choose_spec.2.mono
        interior_subset).differentiableWithinAt
    · intro s hs
      obtain ⟨k, hk, hder⟩ := hg s (interior_subset hs)
      rwa [(hder.hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
  have h := ha (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simpa [g, h0, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos (H t))] using h

variable {m} {v : ℝ → Point} {T : ℝ}

private lemma Segment.dx (hv : m.Segment v T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => (v s).1) (m.field (v t)).1 (Icc 0 T) t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := v t)).comp_hasDerivWithinAt t (hv t ht).1

private lemma Segment.dy (hv : m.Segment v T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => (v s).2) (m.field (v t)).2 (Icc 0 T) t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := v t)).comp_hasDerivWithinAt t (hv t ht).1

private lemma Segment.bounds (hv : m.Segment v T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (v t).1 ≤ ((v 0).1 + m.s * T) * exp (m.rho * t) ∧
    (v t).2 ≤ (v 0).2 * exp (m.r * t) := by
  obtain ⟨hs, hρ, ha, hc, hd, hr, hb, hh, _⟩ := m.pos
  constructor
  · have h := exp_bound (T := T) (f := fun z => (v z).1 + m.s * (T - z))
        (H := fun z => m.rho * z) (by simp) (by
      intro z hz
      obtain ⟨hx, hy⟩ := (hv z hz).2
      refine ⟨_, _, (hv.dx hz).add (((hasDerivAt_id' z).const_sub T).const_mul
        m.s).hasDerivWithinAt, (hasDerivAt_id' z).const_mul m.rho, ?_⟩
      have hp : m.rho * (v z).1 * (v z).2 / (m.a + (v z).2) ≤ m.rho * (v z).1 := by
        rw [div_le_iff₀ (by positivity : 0 < m.a + (v z).2)]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      dsimp [field]
      linarith only [hp, mul_nonneg (mul_nonneg hc.le hx) hy, mul_nonneg hd.le hx,
        mul_nonneg (mul_nonneg hρ.le hs.le) (sub_nonneg.mpr hz.2)]) ht
    simp only [sub_zero] at h
    exact (le_add_of_nonneg_right (mul_nonneg hs.le (sub_nonneg.mpr ht.2))).trans h
  · refine exp_bound (f := fun s => (v s).2) (H := fun s => m.r * s) (by simp) ?_ ht
    intro z hz
    obtain ⟨hx, hy⟩ := (hv z hz).2
    refine ⟨_, _, hv.dy hz, (hasDerivAt_id' z).const_mul m.r, ?_⟩
    dsimp [field]
    linarith only [mul_nonneg (mul_nonneg hr.le hy) (mul_nonneg hb.le hy),
      mul_nonneg (mul_nonneg hh.le hx) hy]

private lemma segment_of_solution {t : ℝ} (h0 : 0 ≤ (v 0).1) (h1 : 0 ≤ (v 0).2)
    (hv : ∀ z ∈ Icc 0 t, 0 < m.a + (v z).2 ∧ HasDerivAt v (m.field (v z)) z) :
    m.Segment v t := by
  have hcont : ContinuousOn v (Icc 0 t) := fun z hz => (hv z hz).2.continuousAt.continuousWithinAt
  let g := fun z => m.rho * (v z).2 / (m.a + (v z).2) - m.c * (v z).2 - m.d
  let k := fun z => m.r * (1 - m.b * (v z).2) - m.h * (v z).1
  have hg : ContinuousOn g (Icc 0 t) := by
    unfold g
    exact (((continuousOn_const.mul hcont.snd).div (continuousOn_const.add hcont.snd)
      (fun z hz => (hv z hz).1.ne')).sub (continuousOn_const.mul hcont.snd)).sub continuousOn_const
  have hk : ContinuousOn k (Icc 0 t) := by
    unfold k
    fun_prop
  obtain ⟨G, hG⟩ := isCompact_Icc.bddAbove_image hg
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hk
  intro z hz
  have sub : Icc 0 z ⊆ Icc 0 t := Icc_subset_Icc_right hz.2
  refine ⟨(hv z hz).2.hasDerivWithinAt, ?_, ?_⟩
  · apply MathlibExt.Analysis.ODE.ScalarLinearForcing.nonneg_of_hasDerivAt_eq_mul_add_of_nonneg
      (y := fun s => (v s).1) (g := g) (h := fun _ => m.s) (K := G) hz.1 _
      (fun _ _ _ => m.pos.1.le) (fun s hs _ => hG (mem_image_of_mem _ (sub hs))) h0
    intro s hs
    apply ((hasFDerivAt_fst (𝕜 := ℝ) (p := v s)).comp_hasDerivAt s (hv s (sub hs)).2).congr_deriv
    dsimp [field, g]
    ring
  · apply MathlibExt.Analysis.ODE.ScalarLinearForcing.nonneg_of_hasDerivAt_eq_mul_add_of_nonneg
      (y := fun s => (v s).2) (g := k) (h := fun _ => 0) (K := K) hz.1 _
      (fun _ _ _ => le_rfl) (fun s hs _ => hK (mem_image_of_mem _ (sub hs))) h1
    intro s hs
    apply ((hasFDerivAt_snd (𝕜 := ℝ) (p := v s)).comp_hasDerivAt s (hv s (sub hs)).2).congr_deriv
    dsimp [field, k]
    ring

variable (m)

private theorem exists_segment (z : Point) (hx : 0 ≤ z.1) (hy : 0 ≤ z.2) :
    ∃ v, m.Segment v m.T ∧ v 0 = z := by
  let U : Set (ℝ × Point) := {p | 0 < m.a + p.2.2}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.add continuous_snd.snd)
  have ha := m.pos.2.2.1
  have hF (w : Point) (hw : 0 < m.a + w.2) : ContDiffAt ℝ 1 m.field w := by
    unfold field
    fun_prop (disch := exact hw.ne')
  obtain ⟨I, v, hv, _, h0, hI, hsol, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact
      U (fun p => m.field p.2) 0 z hU (by change 0 < m.a + z.2; positivity)
      (fun p hp => ((hF p.2 hp).continuousAt.comp continuousAt_snd).continuousWithinAt) (by
        intro p hp
        obtain ⟨L, W, hW, hL⟩ := (hF p.2 hp).exists_lipschitzOnWith
        exact ⟨L, univ ×ˢ W, prod_mem_nhds univ_mem hW,
          fun _ u w hu hw => hL.dist_le_mul u hu.1.2 w hw.1.2⟩)
  have hseg (t : ℝ) (ht : t ∈ I) : m.Segment v t :=
    segment_of_solution (by rwa [hv]) (by rwa [hv]) fun s hs => hsol s (hI 0 h0 t ht hs)
  suffices m.T ∈ I from ⟨v, hseg _ this, hv⟩
  by_contra hT
  let A := (z.1 + m.s * m.T) * exp (m.rho * m.T)
  let B := z.2 * exp (m.r * m.T)
  have hbox : Icc (0 : ℝ) m.T ×ˢ (Icc 0 A ×ˢ Icc 0 B) ⊆ U :=
    fun p hp => add_pos_of_pos_of_nonneg ha hp.2.2.1
  obtain ⟨c, hc, hout⟩ := (hexit _ (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) hbox).1
  let t := max c 0
  have ht : t ∈ I := max_rec (p := fun s => s ∈ I) (fun _ => hc) (fun _ => h0)
  have ht0 : 0 ≤ t := le_max_right _ _
  have htT : t ≤ m.T := le_of_not_ge fun h => hT (hI 0 h0 t ht ⟨m.time_pos.le, h⟩)
  have hvt := hseg t ht
  obtain ⟨hx', hy'⟩ := hvt.bounds (right_mem_Icc.mpr ht0)
  rw [hv] at hx' hy'
  obtain ⟨hs, hρ, _, _, _, hr, _⟩ := m.pos
  have hT0 := m.time_pos
  refine hout t ht (le_max_left _ _) ⟨⟨ht0, htT⟩, ⟨(hvt t ⟨ht0, le_rfl⟩).2.1, hx'.trans ?_⟩,
    (hvt t ⟨ht0, le_rfl⟩).2.2, hy'.trans ?_⟩
  · unfold A
    gcongr
  · unfold B
    gcongr

private theorem exists_orbit (z : Point) (hx : 0 ≤ z.1) (hy : 0 ≤ z.2) :
    ∃ u, m.orbit u ∧ u 0 0 = z := by
  let Q := {w : Point // 0 ≤ w.1 ∧ 0 ≤ w.2}
  have seg (w : Q) : ∃ v, m.Segment v m.T ∧ v 0 = w.val :=
    m.exists_segment w.val w.property.1 w.property.2
  choose v hv hinit using seg
  let next (w : Q) : Q :=
    ⟨((v w m.T).1 + m.dose, (v w m.T).2), by
      obtain ⟨h, k⟩ := (hv w m.T (right_mem_Icc.mpr m.time_pos.le)).2
      exact ⟨add_nonneg h m.pos.2.2.2.2.2.2.2.2.2.le, k⟩⟩
  let start : ℕ → Q := Nat.rec ⟨z, hx, hy⟩ fun _ w => next w
  exact ⟨fun n => v (start n), ⟨fun n => hv (start n), fun n => hinit (start (n + 1))⟩,
    hinit (start 0)⟩

private lemma profile_deriv (t : ℝ) : HasDerivAt (fun s => (m.profile s).1)
    (m.s - m.d * (m.profile t).1) t := by
  have hd := m.pos.2.2.2.2.1
  have h := ((((hasDerivAt_id' t).const_mul (-m.d)).exp.const_mul
    (m.dose / (1 - exp (-m.d * m.T)))).const_add (m.s / m.d))
  apply h.congr_deriv
  dsimp [profile]
  rw [mul_add, mul_div_cancel₀ _ hd.ne']
  ring

private lemma profile_reset : (m.profile m.T).1 + m.dose = (m.profile 0).1 := by
  have hd := m.pos.2.2.2.2.1
  have h : 0 < 1 - exp (-m.d * m.T) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hd) m.time_pos))
  simp only [profile, mul_zero, exp_zero, mul_one]
  linarith only [div_mul_cancel₀ m.dose h.ne']

private lemma profile_orbit : m.orbit (fun _ => m.profile) := by
  refine ⟨fun _ t _ => ⟨?_, ?_, le_rfl⟩, fun _ => Prod.ext m.profile_reset.symm rfl⟩
  · have hv := (m.profile_deriv t).prodMk (hasDerivAt_const t (0 : ℝ))
    apply hv.hasDerivWithinAt.congr_deriv
    simp [field, profile]
  · obtain ⟨hs, _, _, _, hd, _, _, _, hT, hD⟩ := m.pos
    have h : 0 < 1 - exp (-m.d * m.T) :=
      sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hd) hT))
    dsimp [profile]
    positivity

-- An antiderivative of the transverse growth rate along the reference profile.
private def growth (t : ℝ) : ℝ :=
  m.r * t - m.h * (m.s * t + (m.profile 0).1 - (m.profile t).1) / m.d

private lemma growth_deriv (t : ℝ) : HasDerivAt m.growth (m.r - m.h * (m.profile t).1) t := by
  have hd := m.pos.2.2.2.2.1
  apply (((hasDerivAt_id' t).const_mul m.r).sub (((((hasDerivAt_id' t).const_mul m.s).add_const
    (m.profile 0).1).sub (m.profile_deriv t)).const_mul m.h |>.div_const m.d)).congr_deriv
  field_simp
  ring

private lemma growth_end : m.growth m.T = m.h / m.d * (m.critical - m.dose) := by
  have hd := m.pos.2.2.2.2.1
  have hh := m.pos.2.2.2.2.2.2.2.1
  unfold growth critical
  rw [← m.profile_reset]
  field_simp
  ring

-- Compare both signs of the deviation, allowing a bounded forcing term.
private lemma damped_upper {f : ℝ → ℝ} {F : ℝ} (hF : 0 ≤ F)
    (hf : ∀ t ∈ Icc 0 m.T, ∃ p, HasDerivWithinAt f p (Icc 0 m.T) t ∧ p + m.d * f t ≤ F)
    {t : ℝ} (ht : t ∈ Icc 0 m.T) : f t ≤ f 0 * exp (-m.d * t) + F * t := by
  have hd := m.pos.2.2.2.2.1
  have h := exp_bound (f := fun s => f s - F * s) (H := fun s => -m.d * s) (by simp) (by
    intro s hs
    obtain ⟨p, hp, h⟩ := hf s hs
    refine ⟨_, _, hp.sub ((hasDerivAt_id' s).const_mul F).hasDerivWithinAt,
      (hasDerivAt_id' s).const_mul (-m.d), ?_⟩
    linarith only [h, mul_nonneg hd.le (mul_nonneg hF hs.1)]) ht
  simpa only [mul_zero, sub_zero] using (sub_le_iff_le_add.mp h)

private lemma damped_bound {f : ℝ → ℝ} {F : ℝ} (hF : 0 ≤ F)
    (hf : ∀ t ∈ Icc 0 m.T, ∃ p, HasDerivWithinAt f p (Icc 0 m.T) t ∧ |p + m.d * f t| ≤ F)
    {t : ℝ} (ht : t ∈ Icc 0 m.T) : |f t| ≤ |f 0| * exp (-m.d * t) + F * t := by
  rw [abs_le]
  constructor
  · have h := m.damped_upper (f := fun s => -f s) hF (by
      intro s hs
      obtain ⟨p, hp, h⟩ := hf s hs
      exact ⟨_, hp.neg, by linarith only [(abs_le.mp h).1]⟩) ht
    have hneg := mul_le_mul_of_nonneg_right (neg_le_abs (f 0)) (exp_pos (-m.d * t)).le
    linarith only [h, hneg]
  · refine le_trans (m.damped_upper (f := f) hF ?_ ht) ?_
    · intro s hs
      obtain ⟨p, hp, h⟩ := hf s hs
      exact ⟨p, hp, (abs_le.mp h).2⟩
    · exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le) le_rfl

private lemma dist_profile {z : Point} (hz : 0 ≤ z.2) (t : ℝ) :
    dist z (m.profile t) = max |z.1 - (m.profile t).1| z.2 := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, show (m.profile t).2 = 0 from rfl,
    sub_zero, abs_of_nonneg hz]

private lemma forcing_bound {z : Point} (hx : 0 ≤ z.1) (hy : 0 ≤ z.2) (t : ℝ) :
    |(m.field z).1 - (m.s - m.d * (m.profile t).1) + m.d * (z.1 - (m.profile t).1)| ≤
      (m.rho / m.a + m.c) * z.1 * z.2 := by
  obtain ⟨_, hρ, ha, hc, _⟩ := m.pos
  have hk : |m.rho / (m.a + z.2) - m.c| ≤ m.rho / m.a + m.c := by
    have h := div_le_div_of_nonneg_left hρ.le ha (le_add_of_nonneg_right hy)
    rw [abs_le]
    constructor <;> linarith [show 0 < m.rho / (m.a + z.2) by positivity]
  rw [show (m.field z).1 - (m.s - m.d * (m.profile t).1) + m.d * (z.1 - (m.profile t).1) =
      (m.rho / (m.a + z.2) - m.c) * z.1 * z.2 by dsimp [field]; ring,
    abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hx) hy

-- A single constant controls both the whole segment and the off-diagonal term at its end.
private lemma segment_estimates : ∃ K > (0 : ℝ), ∀ v, m.Segment v m.T →
    dist (v 0) (m.profile 0) ≤ 1 →
    (∀ t ∈ Icc 0 m.T, dist (v t) (m.profile t) ≤ K * dist (v 0) (m.profile 0)) ∧
    |(v m.T).1 - (m.profile m.T).1| ≤
      |(v 0).1 - (m.profile 0).1| * exp (-m.d * m.T) + K * (v 0).2 := by
  obtain ⟨hs, hρ, ha, hc, hd, hr, _, _, hT, _⟩ := m.pos
  have hX := (m.profile_orbit.1 0 0 (left_mem_Icc.mpr hT.le)).2.1
  change 0 ≤ (m.profile 0).1 at hX
  let E := exp (m.r * m.T)
  let M := ((m.profile 0).1 + 1 + m.s * m.T) * exp (m.rho * m.T)
  let F := (m.rho / m.a + m.c) * M * E
  have hE : 0 < E := exp_pos _
  have hM : 0 < M := by unfold M; positivity
  have hF : 0 < F := by unfold F; positivity
  let K := 1 + F * m.T + E
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro v hv hsmall
  obtain ⟨hx, hy⟩ := (hv 0 (left_mem_Icc.mpr hT.le)).2
  have h0 := (le_max_left _ _).trans ((m.dist_profile hy 0).symm.le.trans hsmall)
  have hx0 : (v 0).1 ≤ (m.profile 0).1 + 1 := by linarith only [(abs_le.mp h0).2]
  have hb (t) (ht : t ∈ Icc 0 m.T) : (v t).1 ≤ M ∧ (v t).2 ≤ E * (v 0).2 := by
    obtain ⟨h₁, h₂⟩ := hv.bounds ht
    constructor
    · refine h₁.trans ?_
      unfold M
      gcongr
      exact ht.2
    · rw [mul_comm E]
      refine h₂.trans ?_
      unfold E
      gcongr
      exact ht.2
  have hu (t) (ht : t ∈ Icc 0 m.T) : |(v t).1 - (m.profile t).1| ≤
      |(v 0).1 - (m.profile 0).1| * exp (-m.d * t) + F * (v 0).2 * t := by
    refine m.damped_bound (f := fun z => (v z).1 - (m.profile z).1)
      (mul_nonneg hF.le hy) ?_ ht
    intro z hz
    obtain ⟨hxz, hyz⟩ := (hv z hz).2
    refine ⟨_, (hv.dx hz).sub (m.profile_deriv z).hasDerivWithinAt,
      (m.forcing_bound hxz hyz z).trans ?_⟩
    obtain ⟨h₁, h₂⟩ := hb z hz
    unfold F
    rw [mul_assoc _ E]
    gcongr
  constructor
  · intro t ht
    rw [m.dist_profile (hv t ht).2.2 t, m.dist_profile hy 0]
    have he : exp (-m.d * t) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) ht.1)
    have hK : 1 + F * m.T ≤ K := le_add_of_nonneg_right hE.le
    have hKE : E ≤ K := le_add_of_nonneg_left (by positivity)
    refine max_le ((hu t ht).trans ?_) ((hb t ht).2.trans ?_)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right hK
        ((abs_nonneg _).trans (le_max_left _ _)))
      rw [add_mul, one_mul, mul_right_comm F]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) he).trans (le_max_left _ _))
        (mul_le_mul (mul_le_mul_of_nonneg_left ht.2 hF.le) (le_max_right _ _) hy
          (mul_nonneg hF.le hT.le))
    · exact mul_le_mul hKE (le_max_right _ _) hy (hE.le.trans hKE)
  · refine (hu m.T (right_mem_Icc.mpr hT.le)).trans (add_le_add le_rfl ?_)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by unfold K; linarith only [hE]) hy

private lemma transverse {v : ℝ → Point} (hv : m.Segment v m.T) {e : ℝ}
    (hclose : ∀ t ∈ Icc 0 m.T, (m.r * m.b + m.h) * dist (v t) (m.profile t) ≤ e) :
    (v 0).2 * exp (m.growth m.T - e * m.T) ≤ (v m.T).2 ∧
    (v m.T).2 ≤ (v 0).2 * exp (m.growth m.T + e * m.T) := by
  obtain ⟨_, _, _, _, _, hr, hb, hh, hT, _⟩ := m.pos
  have hcoef (t) (ht : t ∈ Icc 0 m.T) :
      |m.r * m.b * (v t).2 + m.h * ((v t).1 - (m.profile t).1)| ≤ e := by
    have hy := (hv t ht).2.2
    refine (abs_add_le _ _).trans (le_trans ?_ (hclose t ht))
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hr.le hb.le) hy), abs_mul,
      abs_of_pos hh, m.dist_profile hy, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hr.le hb.le))
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hh.le)
  have hg : m.growth 0 = 0 := by simp [growth]
  constructor
  · have h := exp_bound (f := fun s => -(v s).2) (H := fun s => m.growth s - e * s)
        (by simp [hg]) (by
      intro t ht
      refine ⟨_, _, (hv.dy ht).neg, (m.growth_deriv t).sub ((hasDerivAt_id' t).const_mul e), ?_⟩
      dsimp [field]
      linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (hcoef t ht)).2 (hv t ht).2.2])
        (right_mem_Icc.mpr hT.le)
    simpa only [neg_mul, neg_le_neg_iff] using h
  · refine exp_bound (f := fun s => (v s).2) (H := fun s => m.growth s + e * s)
      (by simp [hg]) ?_ (right_mem_Icc.mpr hT.le)
    intro t ht
    refine ⟨_, _, hv.dy ht, (m.growth_deriv t).add ((hasDerivAt_id' t).const_mul e), ?_⟩
    dsimp [field]
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (hcoef t ht)).1 (hv t ht).2.2]

-- The return error in x is unchanged by the jump. The transverse estimate uses a
-- symmetric tolerance in the log multiplier over a period.
private theorem cycle_estimates (η : ℝ) (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∃ K > (0 : ℝ), ∀ u, m.orbit u → ∀ n : ℕ,
      dist (u n 0) (m.profile 0) ≤ δ →
      (∀ t ∈ Icc 0 m.T, dist (u n t) (m.profile t) ≤ K * dist (u n 0) (m.profile 0)) ∧
      |(u (n + 1) 0).1 - (m.profile 0).1| ≤
        |(u n 0).1 - (m.profile 0).1| * exp (-m.d * m.T) + K * (u n 0).2 ∧
      (u n 0).2 * exp (m.growth m.T - η) ≤ (u (n + 1) 0).2 ∧
      (u (n + 1) 0).2 ≤ (u n 0).2 * exp (m.growth m.T + η) := by
  obtain ⟨K, hK, hest⟩ := m.segment_estimates
  obtain ⟨_, _, _, _, _, hr, hb, hh, hT, _⟩ := m.pos
  let L := m.r * m.b + m.h
  have hL : 0 < L := by unfold L; positivity
  refine ⟨min 1 (η / m.T / (L * K)), by positivity, K, hK, ?_⟩
  intro u hu n hn
  obtain ⟨hsmall, hδ⟩ := le_min_iff.mp hn
  obtain ⟨hphase, hx⟩ := hest _ (hu.1 n) hsmall
  have hy := m.transverse (v := u n) (hu.1 n) (e := η / m.T) (by
    intro t ht
    refine (mul_le_mul_of_nonneg_left (hphase t ht) hL.le).trans ?_
    rw [← mul_assoc, mul_comm (L * K)]
    exact (le_div_iff₀ (by positivity : 0 < L * K)).mp hδ)
  rw [div_mul_cancel₀ _ hT.ne'] at hy
  refine ⟨hphase, ?_⟩
  rw [hu.2 n, ← m.profile_reset, add_sub_add_right_eq_sub, m.profile_reset]
  exact ⟨hx, hy⟩

private def weight (w : ℝ) (z : Point) : ℝ := |z.1 - (m.profile 0).1| + w * z.2

private lemma weight_bounds {z : Point} (hy : 0 ≤ z.2) {w : ℝ} (hw : 1 ≤ w) :
    dist z (m.profile 0) ≤ m.weight w z ∧ m.weight w z ≤ (1 + w) * dist z (m.profile 0) := by
  have hw0 := zero_le_one.trans hw
  rw [m.dist_profile hy]
  unfold weight
  constructor
  · exact max_le (le_add_of_nonneg_right (mul_nonneg hw0 hy))
      ((le_mul_of_one_le_left hy hw).trans (le_add_of_nonneg_left (abs_nonneg _)))
  · rw [add_mul, one_mul]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) hw0)

private lemma decay (h : m.growth m.T < 0) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ q ∈ Ioo (0 : ℝ) 1, ∀ u, m.orbit u →
      dist (u 0 0) (m.profile 0) < δ → ∀ n t, t ∈ Icc 0 m.T →
      dist (u n t) (m.profile t) ≤ C * dist (u 0 0) (m.profile 0) * q ^ n := by
  obtain ⟨δ, hδ, K, hK, step⟩ := m.cycle_estimates (-m.growth m.T / 2) (by linarith)
  let a := max (exp (-m.d * m.T)) (exp (m.growth m.T + -m.growth m.T / 2))
  have ha : a < 1 := max_lt (exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos m.pos.2.2.2.2.1) m.time_pos))
    (exp_lt_one_iff.mpr (by linarith))
  obtain ⟨q, haq, hq⟩ := exists_between ha
  have hxq : exp (-m.d * m.T) ≤ q := (le_max_left _ _).trans haq.le
  have hq0 := (exp_pos _).trans_le hxq
  let w := 1 + K / (q - a)
  have hgap : 0 < q - a := sub_pos.mpr haq
  have hw : 1 ≤ w := le_add_of_nonneg_right (by positivity)
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  have hwq : K + w * a ≤ q * w := by
    unfold w
    linarith only [hgap, div_mul_cancel₀ K hgap.ne']
  refine ⟨δ / (1 + w), by positivity, K * (1 + w), by positivity, q, ⟨hq0, hq⟩, ?_⟩
  intro u hu hinit
  let D := (1 + w) * dist (u 0 0) (m.profile 0)
  have hD : D ≤ δ := by
    unfold D
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity : 0 < 1 + w)).mp hinit).le
  have hD0 : 0 ≤ D := by unfold D; positivity
  have hbd (n : ℕ) := m.weight_bounds
    (hu.1 n 0 (left_mem_Icc.mpr m.time_pos.le)).2.2 hw
  have hball (n : ℕ) (hn : m.weight w (u n 0) ≤ D * q ^ n) :
      dist (u n 0) (m.profile 0) ≤ δ :=
    (hbd n).1.trans (hn.trans ((mul_le_of_le_one_right hD0 (pow_le_one₀ hq0.le hq.le)).trans hD))
  have hseq (n : ℕ) : m.weight w (u n 0) ≤ D * q ^ n := by
    induction n with
    | zero => simpa only [pow_zero, mul_one] using (hbd 0).2
    | succ n ih =>
      obtain ⟨_, hx, _, hy⟩ := step u hu n (hball n ih)
      have hy0 := (hu.1 n 0 (left_mem_Icc.mpr m.time_pos.le)).2.2
      have hya : (u (n + 1) 0).2 ≤ (u n 0).2 * a :=
        hy.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hy0)
      rw [pow_succ, ← mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hq0.le)
      unfold weight
      linarith only [hx, mul_le_mul_of_nonneg_left hya hw0.le,
        mul_le_mul_of_nonneg_right hwq hy0,
        mul_le_mul_of_nonneg_left hxq (abs_nonneg ((u n 0).1 - (m.profile 0).1))]
  intro n t ht
  refine ((step u hu n (hball n (hseq n))).1 t ht).trans ?_
  rw [mul_assoc K (1 + w), mul_assoc K]
  exact mul_le_mul_of_nonneg_left ((hbd n).1.trans (hseq n)) hK.le

private lemma stable_attracting (h : m.critical < m.dose) : m.stable ∧ m.attracting := by
  have hd := m.pos.2.2.2.2.1
  have hh := m.pos.2.2.2.2.2.2.2.1
  obtain ⟨δ, hδ, C, hC, q, hq, hdec⟩ := m.decay (by
    rw [m.growth_end]
    exact mul_neg_of_pos_of_neg (div_pos hh hd) (sub_neg.mpr h))
  constructor
  · intro ε hε
    refine ⟨min δ (ε / C), by positivity, ?_⟩
    intro u hu hinit n t ht
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hinit
    refine (hdec u hu h₁ n t ht).trans_lt ?_
    refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq.1.le hq.2.le)).trans_lt ?_
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp h₂
  · refine ⟨δ, hδ, ?_⟩
    intro u hu hinit ε hε
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).const_mul
      (C * dist (u 0 0) (m.profile 0))
    rw [mul_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
    exact fun t ht => (hdec u hu hinit n t ht).trans_lt hn

private lemma unstable (h : m.dose < m.critical) : ¬m.stable := by
  have hd := m.pos.2.2.2.2.1
  have hh := m.pos.2.2.2.2.2.2.2.1
  have hg : 0 < m.growth m.T := by
    rw [m.growth_end]
    exact mul_pos (div_pos hh hd) (sub_pos.mpr h)
  obtain ⟨δ, hδ, K, _, step⟩ := m.cycle_estimates (m.growth m.T / 2) (half_pos hg)
  let q := exp (m.growth m.T - m.growth m.T / 2)
  have hq : 1 < q := one_lt_exp_iff.mpr (by linarith)
  intro hs
  obtain ⟨r, hr, hstay⟩ := hs δ hδ
  have hX := (m.profile_orbit.1 0 0 (left_mem_Icc.mpr m.time_pos.le)).2.1
  obtain ⟨u, hu, hinit⟩ := m.exists_orbit ((m.profile 0).1, r / 2) hX (half_pos hr).le
  have hdist : dist (u 0 0) (m.profile 0) < r := by
    rw [hinit, m.dist_profile (show 0 ≤ ((m.profile 0).1, r / 2).2 from (half_pos hr).le)]
    simpa only [sub_self, abs_zero, max_lt_iff] using And.intro hr (half_lt_self hr)
  have hpost (n : ℕ) := hstay u hu hdist n 0 (left_mem_Icc.mpr m.time_pos.le)
  have hgrowth (n : ℕ) : r / 2 * q ^ n ≤ (u n 0).2 := by
    induction n with
    | zero => simp [hinit]
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right ih (zero_le_one.trans hq.le)).trans
        (step u hu n (hpost n).le).2.2.1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (δ / (r / 2)) hq
  have hout := (div_lt_iff₀ (half_pos hr)).mp hn
  rw [mul_comm] at hout
  have hin := hpost n
  rw [m.dist_profile (hu.1 n 0 (left_mem_Icc.mpr m.time_pos.le)).2.2] at hin
  exact (hout.trans_le (hgrowth n)).not_ge (max_lt_iff.mp hin).2.le

/-- **CTL dose threshold for tumour-free stability.** Between successive pulses the state
satisfies $x'=s+\rho xy/(a+y)-cxy-dx$ and $y'=ry(1-by)-hxy$. Every $T$ units of time the
pulse adds $D$ to $x$ and leaves $y$ unchanged. All parameters are positive. The tumour-free
profile on a period is $(s/d+D e^{-dt}/(1-e^{-dT}),0)$, with $t=0$ just after a pulse and
$t=T$ just before the next. It repeats as a solution. Above $D_c=(rd-hs)T/h$ it is Lyapunov
stable and attracts all sufficiently close nonnegative post-pulse starts uniformly in phase.
Below $D_c$ it is unstable. Derived here as well: every nonnegative post-pulse state starts
a forward trajectory.

Source: L. Pang, L. Shen and Z. Zhao, *Mathematical Modelling and Analysis of the Tumor
Treatment Regimens with Pulsed Immunotherapy and Chemotherapy*, Computational and Mathematical
Methods in Medicine (2016), 6260474, Section 2.1, system (2), Eqs. (4)–(5), Theorem 2 (Eq. (7))
and Remark 3, <https://doi.org/10.1155/2016/6260474>, PMCID PMC4779848 (not read; unverified). -/
theorem threshold :
    m.orbit (fun _ => m.profile) ∧
    (∀ z : Point, 0 ≤ z.1 → 0 ≤ z.2 → ∃ u, m.orbit u ∧ u 0 0 = z) ∧
    (m.critical < m.dose → m.stable ∧ m.attracting) ∧
    (m.dose < m.critical → ¬m.stable) :=
  ⟨m.profile_orbit, m.exists_orbit, m.stable_attracting, m.unstable⟩

end Model
end PulsedThreshold
