/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib

/-!
# Strict local maxima and sign drops of the derivative on a grid

If a `C¹` real function `f` whose derivative is analytic at `a` has a strict local maximum at `a`,
then `f'` is positive just left of `a` and negative just right of `a`. Consequently, for a
periodic function `g` with such sign windows at finitely many points of one period, every fine
enough uniform grid has at least as many "drops" (grid steps where `g` passes from positive to
nonpositive) as there are points.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace MathlibExt.Geometry.FaryMilnor.Crofton

/-- **Sign window at a strict local maximum.** If $f \colon \mathbb{R} \to \mathbb{R}$ is
differentiable with continuous derivative, $f'$ is analytic at $a$, and $f$ has a strict local
maximum at $a$, then for some $\zeta > 0$ the derivative $f'$ is positive on $(a - \zeta, a)$ and
negative on $(a, a + \zeta)$. -/
theorem exists_sign_window {f : ℝ → ℝ} {a : ℝ} (hd : Differentiable ℝ f)
    (hc : Continuous (deriv f)) (ha : AnalyticAt ℝ (deriv f) a)
    (hmax : ∀ᶠ s in 𝓝[≠] a, f s < f a) :
    ∃ ζ > 0, (∀ t ∈ Ioo (a - ζ) a, 0 < deriv f t) ∧ ∀ t ∈ Ioo a (a + ζ), deriv f t < 0 := by
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exfalso
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h0
    have hconst : ∀ᶠ s in 𝓝 a, f s = f a := by
      filter_upwards [Metric.ball_mem_nhds a hε] with s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      rcases lt_trichotomy s a with hlt | heq | hgt
      · obtain ⟨c, hcm, hcd⟩ := exists_deriv_eq_slope f hlt hd.continuous.continuousOn
          hd.differentiableOn
        have : deriv f c = 0 := hball (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hcm.1, hcm.2, abs_lt.1 hs])
        rw [this, eq_comm, div_eq_zero_iff] at hcd
        rcases hcd with h | h <;> linarith
      · rw [heq]
      · obtain ⟨c, hcm, hcd⟩ := exists_deriv_eq_slope f hgt hd.continuous.continuousOn
          hd.differentiableOn
        have : deriv f c = 0 := hball (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hcm.1, hcm.2, abs_lt.1 hs])
        rw [this, eq_comm, div_eq_zero_iff] at hcd
        rcases hcd with h | h <;> linarith
    obtain ⟨s, hs1, hs2⟩ := (hmax.and (nhdsWithin_le_nhds hconst)).exists
    linarith
  · obtain ⟨ζ, hζ, hP⟩ := (Metric.nhdsWithin_basis_ball.eventually_iff).1 (hne.and hmax)
    have hw : ∀ x, a - ζ < x → x < a + ζ → x ≠ a → deriv f x ≠ 0 ∧ f x < f a := by
      intro x h1 h2 h3
      refine hP ⟨?_, h3⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    refine ⟨ζ, hζ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · by_contra hneg
      have ht0 : deriv f t < 0 :=
        lt_of_le_of_ne (not_lt.1 hneg) (hw t ht.1 (by linarith [ht.2]) ht.2.ne).1
      have hall : ∀ s ∈ Ioo t a, deriv f s < 0 := by
        intro s hs
        by_contra hpos
        have hs0 : 0 < deriv f s := lt_of_le_of_ne (not_lt.1 hpos)
          (hw s (by linarith [ht.1, hs.1]) (by linarith [hs.2]) hs.2.ne).1.symm
        obtain ⟨c, hcm, hc0⟩ := intermediate_value_Ioo hs.1.le hc.continuousOn ⟨ht0, hs0⟩
        exact (hw c (by linarith [ht.1, hcm.1]) (by linarith [hcm.2, hs.2])
          (by linarith [hcm.2, hs.2])).1 hc0
      have hanti : StrictAntiOn f (Icc t a) := strictAntiOn_of_deriv_neg (convex_Icc t a)
        hd.continuous.continuousOn (by rw [interior_Icc]; exact hall)
      have h1 := hanti ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2
      have h2 := (hw t ht.1 (by linarith [ht.2]) ht.2.ne).2
      linarith
    · by_contra hneg
      have ht0 : 0 < deriv f t :=
        lt_of_le_of_ne (not_lt.1 hneg) (hw t (by linarith [ht.1]) ht.2 ht.1.ne').1.symm
      have hall : ∀ s ∈ Ioo a t, 0 < deriv f s := by
        intro s hs
        by_contra hpos
        have hs0 : deriv f s < 0 := lt_of_le_of_ne (not_lt.1 hpos)
          (hw s (by linarith [hs.1]) (by linarith [ht.2, hs.2]) hs.1.ne').1
        obtain ⟨c, hcm, hc0⟩ := intermediate_value_Ioo hs.2.le hc.continuousOn ⟨hs0, ht0⟩
        exact (hw c (by linarith [hs.1, hcm.1]) (by linarith [hcm.2, ht.2])
          (by linarith [hcm.1, hs.1])).1 hc0
      have hmono : StrictMonoOn f (Icc a t) := strictMonoOn_of_deriv_pos (convex_Icc a t)
        hd.continuous.continuousOn (by rw [interior_Icc]; exact hall)
      have h1 := hmono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
      have h2 := (hw t (by linarith [ht.1]) ht.2 ht.1.ne').2
      linarith

/-- **Grid points.** For a period $P$ and natural numbers $N \ge 1$ and $k$, the point $P k / N$
of the uniform grid of mesh $P / N$. (For $N = 0$ the value is $0$ and there is no grid.) -/
def gridPoint (P : ℝ) (N k : ℕ) : ℝ :=
  P * k / N

/-- **Grid index.** For a period `P > 0`, `N ≥ 1` and `x : ℝ`, the index `⌈x N / P⌉ - 1` of the
grid step `(P k / N, P (k + 1) / N]` that contains `x` when `0 < x ≤ P`. -/
private def gridIndex (P : ℝ) (N : ℕ) (x : ℝ) : ℕ :=
  ⌈x * N / P⌉₊ - 1

/-- For `0 < x ≤ P` and `N ≥ 1`, the grid index `k` of `x` satisfies `k < N` and
`x - P / N ≤ P k / N < x ≤ P (k + 1) / N`. -/
private theorem gridIndex_spec {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hx : x ∈ Ioc 0 P) :
    gridIndex P N x < N ∧ gridPoint P N (gridIndex P N x) < x ∧
      x ≤ gridPoint P N (gridIndex P N x + 1) ∧ x - P / N ≤ gridPoint P N (gridIndex P N x) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set y := x * N / P with hy
  have hy0 : 0 < y := by have := hx.1; positivity
  have hyN : y ≤ N := by
    rw [hy, div_le_iff₀ hP]; nlinarith [hx.2]
  have hc1 : 1 ≤ ⌈y⌉₊ := Nat.ceil_pos.2 hy0
  have hk : gridIndex P N x + 1 = ⌈y⌉₊ := Nat.sub_add_cancel hc1
  have hkR : (gridIndex P N x : ℝ) = ⌈y⌉₊ - 1 := by
    rw [← hk]; push_cast; ring
  have hle := Nat.le_ceil y
  have hlt := Nat.ceil_lt_add_one hy0.le
  have hxy : x = P * y / N := by rw [hy]; field_simp
  have hcN : ⌈y⌉₊ ≤ N := Nat.ceil_le.2 hyN
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [gridPoint, hkR, hxy]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hP) hN'
  · rw [gridPoint, hk, hxy]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hP.le) hN'.le
  · rw [gridPoint, hkR, hxy, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ hN'.le
    nlinarith

/-- **Lift to `(0, P]`.** The point `x` itself, except that `0` is replaced by `P`. -/
private def liftPeriod (P x : ℝ) : ℝ :=
  if x = 0 then P else x

/-- For `x ∈ [0, P)`, the lifted point `liftPeriod P x` lies in `(0, P]`. -/
private theorem liftPeriod_mem {P x : ℝ} (hx : x ∈ Ico 0 P) : liftPeriod P x ∈ Ioc 0 P := by
  unfold liftPeriod
  split_ifs with h
  · exact ⟨by linarith [hx.1, hx.2], le_rfl⟩
  · exact ⟨lt_of_le_of_ne hx.1 (Ne.symm h), hx.2.le⟩

/-- The lift `liftPeriod P` is injective on `[0, P)`. -/
private theorem liftPeriod_injOn {P : ℝ} : InjOn (liftPeriod P) (Ico 0 P) := by
  intro x hx y hy hxy
  unfold liftPeriod at hxy
  split_ifs at hxy with h1 h2 h2
  · rw [h1, h2]
  · exact absurd hxy.symm (ne_of_lt hy.2)
  · exact absurd hxy (ne_of_lt hx.2)
  · exact hxy

/-- **Many drops on fine grids.** Let $g$ be $P$-periodic with $P > 0$, and let $F$ be a finite
subset of $[0, P)$ such that at each $a \in F$, for some $\zeta > 0$, $g > 0$ on $(a - \zeta, a)$
and $g \le 0$ on $[a, a + \zeta)$. Then for all large $N$, the number of $k < N$ with
$g(P k / N) > 0 \ge g(P (k + 1) / N)$ is at least the number of elements of $F$. -/
theorem eventually_card_le_card_drops {g : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (hg : Function.Periodic g P) (F : Finset ℝ) (hF : ∀ a ∈ F, a ∈ Ico 0 P)
    (hwin : ∀ a ∈ F, ∃ ζ > 0, (∀ t ∈ Ioo (a - ζ) a, 0 < g t) ∧ ∀ t ∈ Ico a (a + ζ), g t ≤ 0) :
    ∀ᶠ N : ℕ in atTop, F.card ≤ ((Finset.range N).filter fun k ↦
      0 < g (gridPoint P N k) ∧ g (gridPoint P N (k + 1)) ≤ 0).card := by
  classical
  -- the windows transported to the lifted points
  have hwin' : ∀ a ∈ F, ∃ ζ > 0, (∀ t ∈ Ioo (liftPeriod P a - ζ) (liftPeriod P a), 0 < g t) ∧
      ∀ t ∈ Ico (liftPeriod P a) (liftPeriod P a + ζ), g t ≤ 0 := by
    intro a ha
    obtain ⟨ζ, hζ, h1, h2⟩ := hwin a ha
    refine ⟨ζ, hζ, ?_⟩
    unfold liftPeriod
    split_ifs with h
    · subst h
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · rw [← hg.sub_eq]; exact h1 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · rw [← hg.sub_eq]; exact h2 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · exact ⟨h1, h2⟩
  let ζ : ℝ → ℝ := fun a ↦ if ha : a ∈ F then (hwin' a ha).choose else 1
  have hζ : ∀ a ∈ F, 0 < ζ a ∧ (∀ t ∈ Ioo (liftPeriod P a - ζ a) (liftPeriod P a), 0 < g t) ∧
      ∀ t ∈ Ico (liftPeriod P a) (liftPeriod P a + ζ a), g t ≤ 0 := by
    intro a ha
    simp only [ζ, ha, ↓reduceDIte]
    exact (hwin' a ha).choose_spec
  have hmesh : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, P / N < ε := fun ε hε ↦
    (tendsto_const_div_atTop_nhds_zero_nat P).eventually (gt_mem_nhds hε)
  have E1 : ∀ᶠ N : ℕ in atTop, ∀ a ∈ F, P / N < ζ a :=
    (eventually_all_finset F).2 fun a ha ↦ hmesh _ (hζ a ha).1
  have E2 : ∀ᶠ N : ℕ in atTop, ∀ a ∈ F, ∀ b ∈ F,
      a ≠ b → P / N < |liftPeriod P a - liftPeriod P b| := by
    refine (eventually_all_finset F).2 fun a ha ↦ (eventually_all_finset F).2 fun b hb ↦ ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h ↦ absurd hab h
    · have : 0 < |liftPeriod P a - liftPeriod P b| := abs_pos.2 (sub_ne_zero.2
        fun h ↦ hab (liftPeriod_injOn (hF a ha) (hF b hb) h))
      filter_upwards [hmesh _ this] with N hN _ using hN
  filter_upwards [E1, E2, eventually_ge_atTop 1] with N h1 h2 hN
  refine Finset.card_le_card_of_injOn (fun a ↦ gridIndex P N (liftPeriod P a)) ?_ ?_
  · intro a ha
    have ha' : a ∈ F := ha
    obtain ⟨hk, hlo, hhi, hlo'⟩ := gridIndex_spec hP hN (liftPeriod_mem (hF a ha'))
    obtain ⟨-, hpos, hneg⟩ := hζ a ha'
    have hm := h1 a ha'
    simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq]
    refine ⟨hk, hpos _ ⟨by linarith, hlo⟩, hneg _ ⟨hhi, ?_⟩⟩
    have : gridPoint P N (gridIndex P N (liftPeriod P a) + 1) =
        gridPoint P N (gridIndex P N (liftPeriod P a)) + P / N := by
      simp only [gridPoint]; push_cast; ring
    rw [this]
    linarith
  · intro a ha b hb hab
    by_contra hne
    have hd := h2 a ha b hb hne
    obtain ⟨-, hloa, hhia, -⟩ := gridIndex_spec hP hN (liftPeriod_mem (hF a ha))
    obtain ⟨-, hlob, hhib, -⟩ := gridIndex_spec hP hN (liftPeriod_mem (hF b hb))
    simp only at hab
    rw [hab] at hloa hhia
    have hstep : gridPoint P N (gridIndex P N (liftPeriod P b) + 1) =
        gridPoint P N (gridIndex P N (liftPeriod P b)) + P / N := by
      simp only [gridPoint]; push_cast; ring
    rw [hstep] at hhia hhib
    have := abs_sub_lt_iff.2 (⟨by linarith, by linarith⟩ :
      liftPeriod P a - liftPeriod P b < P / N ∧ liftPeriod P b - liftPeriod P a < P / N)
    linarith

end MathlibExt.Geometry.FaryMilnor.Crofton
