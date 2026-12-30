/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.DelayedMalaria.Model
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global solutions for the delayed malaria model

Extend the two incidences from a compact set bounded away from zero vector total. The
extensions preserve the signs needed to keep both populations in this set, where the
modified and original equations agree. The discrete-delay existence theorem includes lag zero.
-/

public section

open Set Filter Topology MathlibExt.Analysis.ODE.DiscreteDelay
open scoped NNReal

namespace Domains.Biology.Epidemiology.DelayedMalaria.Parameters

variable {p : Parameters} {h x : ℝ → State}

private structure Box (p : Parameters) (h : ℝ → State) where
  S : ℝ
  I : ℝ
  N : ℝ
  d : ℝ
  hd : 0 < d
  hd' : p.n * d < p.a
  hN : p.a < p.n * N
  hS : p.b < p.m * S
  hI : p.c * S < p.m * I
  init : ∀ t ∈ Icc (-p.τ) 0, h t 0 ≤ S ∧ h t 1 ≤ I ∧ d ≤ total (h t) ∧ total (h t) ≤ N

private lemma box_exists (hh : p.History h) : Nonempty (Box p h) := by
  have hc : ContinuousOn (fun t => total (h t)) (Icc (-p.τ) 0) :=
    ((continuous_apply 2).comp_continuousOn hh.1).add ((continuous_apply 3).comp_continuousOn hh.1)
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (neg_nonpos.mpr p.hτ)) hc
  obtain ⟨d, hd, hd'⟩ := exists_between (lt_min (hh.2 u hu).2 (div_pos p.ha p.hn))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hh.1
  obtain ⟨S, hS⟩ := exists_gt (max B (p.b / p.m))
  obtain ⟨I, hI⟩ := exists_gt (max B (p.c * S / p.m))
  obtain ⟨N, hN⟩ := exists_gt (max (B + B) (p.a / p.n))
  refine ⟨S, I, N, d, hd, (lt_div_iff₀' p.hn).mp (lt_min_iff.mp hd').2,
    (div_lt_iff₀' p.hn).mp (max_lt_iff.mp hN).2, (div_lt_iff₀' p.hm).mp (max_lt_iff.mp hS).2,
    (div_lt_iff₀' p.hm).mp (max_lt_iff.mp hI).2, ?_⟩
  intro t ht
  have hub (i) : h t i ≤ B := (le_abs_self _).trans ((norm_le_pi_norm (h t) i).trans (hB t ht))
  exact ⟨(hub 0).trans (max_lt_iff.mp hS).1.le, (hub 1).trans (max_lt_iff.mp hI).1.le,
    (lt_min_iff.mp hd').1.le.trans (hmin ht),
    (add_le_add (hub 2) (hub 3)).trans (max_lt_iff.mp hN).1.le⟩

private def Box.region (b : Box p h) : Set State :=
  Icc 0 (![b.S, b.I, b.N, b.N] : State) ∩ {z | b.d ≤ total z}

private lemma Box.compact (b : Box p h) : IsCompact b.region :=
  isCompact_Icc.inter_right (isClosed_le continuous_const
    ((continuous_apply 2).add (continuous_apply 3)))

private lemma host_bound {z : State} (hz : Admissible z) :
    0 ≤ p.hostFlow z ∧ p.hostFlow z ≤ p.c * z 0 := by
  have hf := div_nonneg (hz.1 3) hz.2.le
  have hl : fraction z ≤ 1 := (div_le_one hz.2).mpr (le_add_of_nonneg_left (hz.1 2))
  exact ⟨mul_nonneg (mul_nonneg p.hc.le hf) (hz.1 0),
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p.hc.le hl) (hz.1 0)⟩

private lemma extend_flow (b : Box p h) (f : State → ℝ) (i : Fin 4) {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ z ∈ b.region, ContDiffAt ℝ 1 f z)
    (hb : ∀ z ∈ b.region, 0 ≤ f z ∧ f z ≤ a * z i) :
    ∃ g : State → ℝ, (∃ K, LipschitzWith K g) ∧ EqOn f g b.region ∧
      ∀ z, 0 ≤ g z ∧ g z ≤ a * max (z i) 0 := by
  have hl : LocallyLipschitzOn b.region f := by
    intro z hz
    obtain ⟨K, s, hs, hK⟩ := (hf z hz).exists_lipschitzOnWith
    exact ⟨K, s, mem_nhdsWithin_of_mem_nhds hs, hK⟩
  obtain ⟨K, hK⟩ := hl.exists_lipschitzOnWith_of_compact b.compact
  obtain ⟨g, hg, he⟩ := hK.extend_real
  have ha' := (a • ContinuousLinearMap.id ℝ ℝ).lipschitzWith.comp
    ((LipschitzWith.eval (α := fun _ : Fin 4 => ℝ) i).max_const 0)
  refine ⟨fun z => min (max (g z) 0) (a * max (z i) 0),
    ⟨_, (hg.max_const 0).min ha'⟩, ?_, fun z =>
    ⟨le_min (le_max_right _ _) (mul_nonneg ha (le_max_right _ _)), min_le_right _ _⟩⟩
  intro z hz
  obtain ⟨h₀, h₁⟩ := hb z hz
  dsimp only
  rw [← he hz, max_eq_left h₀, max_eq_left (show 0 ≤ z i from hz.1.1 i), min_eq_left h₁]

private noncomputable def rates (p : Parameters) (u v : State → ℝ) (_ : ℝ) (z : State)
    (y : Unit → State) : State :=
  ![p.b - u z - p.m * z 0, u (y ()) - p.m * z 1, p.a - v z - p.n * z 2, v z - p.n * z 3]

private lemma rates_lip (p : Parameters) {u v : State → ℝ} {K L : ℝ≥0}
    (hu : LipschitzWith K u) (hv : LipschitzWith L v) :
    ∃ C, ∀ t, LipschitzWith C fun z : State × (Unit → State) => rates p u v t z.1 z.2 := by
  let F (z : State × (Unit → State)) := rates p u v 0 z.1 z.2
  have hf := LipschitzWith.prod_fst (α := State) (β := Unit → State)
  have ht := (LipschitzWith.eval (α := fun _ : Unit => State) ()).comp
    (LipschitzWith.prod_snd (α := State))
  have he (a : ℝ) (i : Fin 4) := (a • ContinuousLinearMap.id ℝ ℝ).lipschitzWith.comp
    ((LipschitzWith.eval (α := fun _ : Fin 4 => ℝ) i).comp hf)
  have hc (i : Fin 4) : ∃ C, LipschitzWith C fun z => F z i := by
    fin_cases i
    · exact ⟨_, ((LipschitzWith.const p.b).sub (hu.comp hf)).sub (he p.m 0)⟩
    · exact ⟨_, (hu.comp ht).sub (he p.m 1)⟩
    · exact ⟨_, ((LipschitzWith.const p.a).sub (hv.comp hf)).sub (he p.n 2)⟩
    · exact ⟨_, (hv.comp hf).sub (he p.n 3)⟩
  choose C hC using hc
  refine ⟨Finset.univ.sup C, fun _ => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_pi_le_iff (by positivity)]
  exact fun i => ((hC i).weaken (Finset.le_sup (f := C) (Finset.mem_univ i))).dist_le_mul x y

private abbrev Sol (p : Parameters) (u v : State → ℝ) :=
  IsDelaySolution (rates p u v) (fun _ : Unit => p.τ) p.τ

variable {u v : State → ℝ}

private lemma positive {bI : ℝ} (hh : p.History h) (hx : Sol p u v h x)
    (hu : ∀ z, 0 ≤ u z ∧ u z ≤ p.c * max (z 0) 0)
    (hv : ∀ z, 0 ≤ v z ∧ v z ≤ p.k * bI * max (z 2) 0) :
    ∀ t ≥ -p.τ, ∀ i, 0 ≤ x t i := by
  intro t ht i
  rcases le_total t 0 with h₀ | h₀
  · rw [hx.eqOn_history ⟨ht, h₀⟩]
    exact (hh.2 t ⟨ht, h₀⟩).1 i
  have hc (j : Fin 4) : ContinuousOn (fun s => x s j) (Icc 0 t) :=
    (continuous_apply j).comp_continuousOn (hx.continuousOn.mono fun _ hs =>
      (neg_nonpos.mpr p.hτ).trans hs.1)
  have hd (j : Fin 4) (s : ℝ) (hs : s ∈ Ico 0 t) :=
    hasDerivWithinAt_pi.mp (hx.hasDerivWithinAt s hs.1) j
  have hi := (hh.2 0 ⟨neg_nonpos.mpr p.hτ, le_rfl⟩).1
  rw [← hx.eqOn_history ⟨neg_nonpos.mpr p.hτ, le_rfl⟩] at hi
  fin_cases i
  · refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ => 0) (f' := fun _ => 0)
      continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _) (hi 0) (hc 0) (hd 0) ?_
      (right_mem_Icc.mpr h₀)
    intro s _ h
    change 0 < p.b - u (x s) - p.m * x s 0
    have h' := (hu (x s)).2
    rw [← h, max_self, mul_zero] at h'
    rw [← h, mul_zero]
    linarith [p.hb]
  · refine nonneg_of_hasDerivWithinAt_eq_mul_add (c := fun _ => -p.m)
      (A := fun s => u (x (s - p.τ))) continuous_const (hc 1) ?_ (fun s _ => (hu _).1) (hi 1)
      t (right_mem_Icc.mpr h₀)
    intro s hs
    rw [neg_mul, add_comm, ← sub_eq_add_neg]
    exact hd 1 s hs
  · refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ => 0) (f' := fun _ => 0)
      continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _) (hi 2) (hc 2) (hd 2) ?_
      (right_mem_Icc.mpr h₀)
    intro s _ h
    change 0 < p.a - v (x s) - p.n * x s 2
    have h' := (hv (x s)).2
    rw [← h, max_self, mul_zero] at h'
    rw [← h, mul_zero]
    linarith [p.ha]
  · refine nonneg_of_hasDerivWithinAt_eq_mul_add (c := fun _ => -p.n)
      (A := fun s => v (x s)) continuous_const (hc 3) ?_ (fun s _ => (hv _).1) (hi 3)
      t (right_mem_Icc.mpr h₀)
    intro s hs
    rw [neg_mul, add_comm, ← sub_eq_add_neg]
    exact hd 3 s hs

private lemma trapped (b : Box p h) (hx : Sol p u v h x)
    (hp : ∀ t ≥ -p.τ, ∀ i, 0 ≤ x t i)
    (hu : ∀ t ≥ -p.τ, 0 ≤ u (x t) ∧ u (x t) ≤ p.c * x t 0) :
    ∀ t ≥ -p.τ, x t ∈ b.region := by
  have hτ := neg_nonpos.mpr p.hτ
  have hi (s : ℝ) (hs : s ∈ Icc (-p.τ) 0) :
      x s 0 ≤ b.S ∧ x s 1 ≤ b.I ∧ b.d ≤ total (x s) ∧ total (x s) ≤ b.N := by
    rw [hx.eqOn_history hs]
    exact b.init s hs
  have h₀ := hi 0 ⟨hτ, le_rfl⟩
  have hc (j : Fin 4) {t : ℝ} : ContinuousOn (fun s => x s j) (Icc 0 t) :=
    (continuous_apply j).comp_continuousOn (hx.continuousOn.mono fun _ hs => hτ.trans hs.1)
  have hd (j : Fin 4) {t : ℝ} (s : ℝ) (hs : s ∈ Ico 0 t) :=
    hasDerivWithinAt_pi.mp (hx.hasDerivWithinAt s hs.1) j
  have hS (s : ℝ) (hs : -p.τ ≤ s) : x s 0 ≤ b.S := by
    rcases le_total s 0 with ht | ht
    · exact (hi s ⟨hs, ht⟩).1
    refine image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => b.S) (B' := fun _ => 0)
      (hc 0) (hd 0) h₀.1 (fun t => hasDerivAt_const _ _) ?_ (right_mem_Icc.mpr ht)
    intro t ht he
    change p.b - u (x t) - p.m * x t 0 < 0
    rw [he]
    linarith [b.hS, (hu t (hτ.trans ht.1)).1]
  intro t ht
  have hI : x t 1 ≤ b.I := by
    rcases le_total t 0 with h | h
    · exact (hi t ⟨ht, h⟩).2.1
    refine image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => b.I) (B' := fun _ => 0)
      (hc 1) (hd 1) h₀.2.1 (fun s => hasDerivAt_const _ _) ?_ (right_mem_Icc.mpr h)
    intro s hs he
    change u (x (s - p.τ)) - p.m * x s 1 < 0
    rw [he]
    have ht' : -p.τ ≤ s - p.τ := by linarith [hs.1]
    exact sub_neg.mpr (((hu _ ht').2.trans (mul_le_mul_of_nonneg_left
      (hS _ ht') p.hc.le)).trans_lt b.hI)
  have hN : b.d ≤ total (x t) ∧ total (x t) ≤ b.N := by
    rcases le_total t 0 with h | h
    · exact (hi t ⟨ht, h⟩).2.2
    have hT : ContinuousOn (fun s => total (x s)) (Icc 0 t) := (hc 2).add (hc 3)
    have dT (s : ℝ) (hs : s ∈ Ico 0 t) :
        HasDerivWithinAt (fun z => total (x z)) (p.a - p.n * total (x s)) (Ici s) s := by
      convert! (hd 2 s hs).add (hd 3 s hs) using 1
      change p.a - p.n * (x s 2 + x s 3) = (p.a - v (x s) - p.n * x s 2) +
        (v (x s) - p.n * x s 3)
      ring
    constructor
    · refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ => b.d) (f' := fun _ => 0)
        (B := fun s => total (x s)) (a := 0) (b := t)
        continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _) h₀.2.2.1 hT dT ?_
        (right_mem_Icc.mpr h)
      intro s _ he
      exact sub_pos.mpr (he ▸ b.hd')
    · refine image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => b.N) (B' := fun _ => 0)
        hT dT h₀.2.2.2 (fun _ => hasDerivAt_const _ _) ?_ (right_mem_Icc.mpr h)
      intro s _ he
      exact sub_neg.mpr (he.symm ▸ b.hN)
  refine ⟨⟨hp t ht, ?_⟩, hN.1⟩
  intro i
  fin_cases i
  · exact hS t ht
  · exact hI
  · exact (le_add_of_nonneg_right (hp t ht 3)).trans hN.2
  · exact (le_add_of_nonneg_left (hp t ht 2)).trans hN.2

private lemma transfer (b : Box p h) (hu : EqOn p.hostFlow u b.region)
    (hv : EqOn p.vectorFlow v b.region) (ht : ∀ t ≥ -p.τ, x t ∈ b.region) :
    p.Solution h x ↔ Sol p u v h x := by
  have e (t : ℝ) (h₀ : 0 ≤ t) :
      p.field (x t) (x (t - p.τ)) = rates p u v t (x t) (fun _ => x (t - p.τ)) := by
    have hz := ht t ((neg_nonpos.mpr p.hτ).trans h₀)
    simp only [field, rates, hu hz, hv hz, hu (ht (t - p.τ) (by linarith))]
  constructor
  · intro hf
    refine ⟨hf.eqOn_history, hf.continuousOn, fun t h₀ => ?_⟩
    rw [← e t h₀]
    exact hf.hasDerivWithinAt t h₀
  · intro hf
    refine ⟨⟨hf.eqOn_history, hf.continuousOn, fun t h₀ => ?_⟩,
      fun t ht' => ⟨(ht t ht').1.1, b.hd.trans_le (ht t ht').2⟩⟩
    change HasDerivWithinAt x (p.field _ (x (t - p.τ))) _ _
    rw [e t h₀]
    exact hf.hasDerivWithinAt t h₀

/-- Every continuous admissible history has a global solution, unique on the history and
all future times. This includes zero delay. -/
theorem exists_unique_solution (hh : p.History h) :
    (∃ x, p.Solution h x) ∧ ∀ x y, p.Solution h x → p.Solution h y → EqOn x y (Ici (-p.τ)) := by
  obtain ⟨b⟩ := box_exists hh
  have ha (z) (hz : z ∈ b.region) : Admissible z := ⟨hz.1.1, b.hd.trans_le hz.2⟩
  obtain ⟨u, ⟨K, hK⟩, he, hu⟩ := extend_flow b p.hostFlow 0 p.hc.le (by
    intro z hz
    have htot := (ha z hz).2.ne'
    unfold hostFlow fraction total
    fun_prop (disch := exact htot)) (fun z hz => host_bound (ha z hz))
  have hI : 0 ≤ b.I := (hh.2 0 ⟨neg_nonpos.mpr p.hτ, le_rfl⟩).1 1 |>.trans
    (b.init 0 ⟨neg_nonpos.mpr p.hτ, le_rfl⟩).2.1
  obtain ⟨v, ⟨L, hL⟩, he', hv⟩ := extend_flow b p.vectorFlow 2 (mul_nonneg p.hk.le hI)
    (by intros; unfold vectorFlow; fun_prop) (by
      intro z hz
      exact ⟨mul_nonneg (mul_nonneg p.hk.le (hz.1.1 1)) (hz.1.1 2),
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hz.1.2 1) p.hk.le) (hz.1.1 2)⟩)
  obtain ⟨C, hC⟩ := rates_lip p hK hL
  have ht : ∀ _ : Unit, 0 ≤ p.τ ∧ p.τ ≤ p.τ := fun _ => ⟨p.hτ, le_rfl⟩
  have lift {y} (hy : p.Solution h y) : Sol p u v h y := by
    have hs := trapped (u := p.hostFlow) (v := p.vectorFlow) b hy.toIsDelaySolution
      (fun t h₀ => (hy.admissible t h₀).1) (fun t h₀ => host_bound (hy.admissible t h₀))
    exact (transfer b he he' hs).mp hy
  refine ⟨?_, fun _ _ hx hy => IsDelaySolution.eqOn p.hτ ht hC (lift hx) (lift hy)⟩
  obtain ⟨x, _, hx⟩ := exists_isDelaySolution (f := rates p u v) (τ := fun _ : Unit => p.τ)
    p.hτ ht ((hC 0).continuous.comp continuous_snd) hC hh.1
  have hp := positive hh hx hu hv
  have hs := trapped b hx hp (by
    intro t ht
    simpa only [max_eq_left (hp t ht 0)] using hu (x t))
  exact ⟨x, (transfer b he he' hs).mpr hx⟩

end Domains.Biology.Epidemiology.DelayedMalaria.Parameters
