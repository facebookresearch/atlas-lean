/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.WindingNumber
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Clopen

/-!
# Exact one-forms and path independence

All paths have parameter interval $[0,1]$. A path may have corners and may stop. The integral
is taken piece by piece, and a primitive can be recovered by integrating from a base point.
-/

public section

open Set Filter Function MeasureTheory Metric
open scoped Topology unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {a b : E}
  {ω : E → E →L[ℝ] ℝ} {γ : Path a b}

/- The piece `[l, r]` need not lie in `[0, 1]`: outside `[0, 1]` the integrand vanishes, because
the velocity is taken within the parameter interval. -/
private theorem intervalIntegrable_piece {l r : ℝ} (hlr : l ≤ r)
    (hγ : ContDiffOn ℝ 1 γ.extend (Icc l r)) (hω : ContinuousOn ω s) (hγs : range γ ⊆ s) :
    IntervalIntegrable (curveIntegralFun ω γ) volume l r := by
  have hin {l r : ℝ} (hr : r ≤ 1) (hl : 0 ≤ l) (hlr : l ≤ r)
      (hγ : ContDiffOn ℝ 1 γ.extend (Icc l r)) :
      IntervalIntegrable (curveIntegralFun ω γ) volume l r := by
    rcases hlr.lt_or_eq with hlt | rfl
    · have hs' : MapsTo γ.extend (Icc l r) s :=
        fun t _ => hγs (γ.extend_range ▸ mem_range_self t)
      have hc := (hω.comp γ.continuous_extend.continuousOn hs').clm_apply
        (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl)
      refine (hc.intervalIntegrable_of_Icc hlt.le).congr_uIoo fun t ht => ?_
      rw [uIoo_of_le hlt.le] at ht
      simp only [comp_apply, curveIntegralFun_def,
        derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
        derivWithin_of_mem_nhds (Icc_mem_nhds (hl.trans_lt ht.1) (ht.2.trans_le hr))]
    · exact IntervalIntegrable.refl
  have hout : ∀ t, t ∉ Icc (0 : ℝ) 1 → curveIntegralFun ω γ t = 0 := by
    intro t ht
    rw [curveIntegralFun_def, derivWithin_zero_of_notMem_closure
      (by rwa [show (I : Set ℝ) = Icc 0 1 from rfl, closure_Icc]), map_zero]
  have hzero : ∀ c e : ℝ, c ≤ e → (∀ t ∈ Ioo c e, t ∉ Icc (0 : ℝ) 1) →
      IntervalIntegrable (curveIntegralFun ω γ) volume c e := by
    intro c e hce hce'
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun t ht => ?_
    rw [uIoo_of_le hce] at ht
    exact (hout t (hce' t ht)).symm
  by_cases hmid : max l 0 ≤ min r 1
  · have h1 : IntervalIntegrable (curveIntegralFun ω γ) volume l (max l 0) :=
      hzero _ _ (le_max_left _ _) fun t ht ht' => by
        have := ht.2; rw [lt_max_iff] at this
        rcases this with h | h
        · exact absurd ht.1 (not_lt.mpr h.le)
        · exact absurd ht'.1 (not_le.mpr h)
    have h3 : IntervalIntegrable (curveIntegralFun ω γ) volume (min r 1) r :=
      hzero _ _ (min_le_left _ _) fun t ht ht' => by
        have := ht.1; rw [min_lt_iff] at this
        rcases this with h | h
        · exact absurd ht.2 (not_lt.mpr h.le)
        · exact absurd ht'.2 (not_le.mpr h)
    have h2 := hin (min_le_right r 1) (le_max_right l 0) hmid
      (hγ.mono (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)))
    exact (h1.trans h2).trans h3
  · have hcase : r < 0 ∨ 1 < l := by
      by_contra! h
      exact hmid (max_le (le_min hlr h.2) (le_min h.1 zero_le_one))
    refine hzero _ _ hlr fun t ht ht' => ?_
    rcases hcase with h | h
    · linarith [ht.2, ht'.1]
    · linarith [ht.1, ht'.2]

/-- **Integrability of a one-form along a piecewise differentiable path.** Let $\omega$ be a
continuous real-valued linear one-form on a subset $S$ of a real normed space: $\omega(x)$ is
a continuous linear functional at each point, depending continuously on $x\in S$. If a path
$\gamma:[0,1]\to S$ is continuously differentiable on the closed pieces of a finite subdivision,
then $t\mapsto\omega(\gamma(t))(\gamma'(t))$ is integrable on $[0,1]$. The derivative is taken
relative to the parameter interval and a value of zero is used where it does not exist.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.2, Definitions 9.2.1
(p. 71) and 9.2.9 (p. 74). The source uses Euclidean spaces, arbitrary compact parameter intervals
and nonzero velocity on each piece; the real normed-space version on $[0,1]$ allowing zero velocity
is derived here. -/
theorem curveIntegrable_of_isPiecewiseC1 (hγ : γ.IsPiecewiseC1) (hγs : range γ ⊆ s)
    (hω : ContinuousOn ω s) : CurveIntegrable ω γ := by
  obtain ⟨n, p, hm, h0, hn, hC⟩ := hγ
  have h := IntervalIntegrable.trans_iterate (a := p) (n := n) (fun k hk =>
    intervalIntegrable_piece (hm (Nat.le_succ k)) (hC k hk) hω hγs)
  simpa [CurveIntegrable, h0, hn] using h

/-- **Integral of an exact one-form along a piecewise differentiable path.** Consider a real normed
space $E$, a subset $U$, a continuous one-form $\omega$ on $U$ with real values, and a real
function $F:E\to\mathbb R$ with ambient Fréchet derivative $\omega(x)$ at every $x\in U$. A path
$\gamma$ in $U$ from $a$ to $b$, continuously differentiable on each closed piece of a finite
subdivision of $[0,1]$, satisfies $\int_\gamma\omega=F(b)-F(a)$. The integral uses
$\omega(\gamma(t))$ applied to the velocity.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.3, Proposition 9.3.3,
pp. 84–85. The source uses path connected open Euclidean domains, arbitrary compact parameter
intervals and nonzero velocities on the smooth pieces; the ambient-derivative form for arbitrary
subsets and possibly stationary paths on $[0,1]$ is derived here. -/
theorem curveIntegral_eq_sub_of_isPiecewiseC1 (hγ : γ.IsPiecewiseC1) (hγs : range γ ⊆ s)
    (hω : ContinuousOn ω s) {F : E → ℝ} (hF : ∀ x ∈ s, HasFDerivAt F (ω x) x) :
    curveIntegral ω γ = F b - F a := by
  obtain ⟨n, p, hm, h0, hn, hC⟩ := hγ
  have hmem (t : ℝ) : γ.extend t ∈ s := hγs (γ.extend_range ▸ mem_range_self t)
  have hint (k : ℕ) (hk : k < n) :=
    intervalIntegrable_piece (hm (Nat.le_succ k)) (hC k hk) hω hγs
  have hstep (k : ℕ) (hk : k < n) : (∫ t in p k..p (k+1), curveIntegralFun ω γ t) =
      F (γ.extend (p (k+1))) - F (γ.extend (p k)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hm (Nat.le_succ k))
      (f := F ∘ γ.extend) _ _ (hint k hk)
    · exact fun t _ =>
        ((hF _ (hmem t)).continuousAt.comp γ.continuous_extend.continuousAt).continuousWithinAt
    · intro t ht
      have hG := ((hC k hk).differentiableOn one_ne_zero).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)
      have ht0 : 0 < t := lt_of_le_of_lt (h0 ▸ hm (Nat.zero_le k)) ht.1
      have ht1 : t < 1 := lt_of_lt_of_le ht.2 (hn ▸ hm hk)
      rw [curveIntegralFun_def, derivWithin_of_mem_nhds (Icc_mem_nhds ht0 ht1)]
      exact (hF _ (hmem t)).comp_hasDerivAt t hG.hasDerivAt
  calc
    _ = ∫ t in p 0..p n, curveIntegralFun ω γ t := by rw [h0, hn, curveIntegral_def]
    _ = _ := (intervalIntegral.sum_integral_adjacent_intervals hint).symm
    _ = ∑ k ∈ Finset.range n, (F (γ.extend (p (k+1))) - F (γ.extend (p k))) :=
      Finset.sum_congr rfl fun k hk => hstep k (Finset.mem_range.mp hk)
    _ = _ := by rw [Finset.sum_range_sub (fun k => F (γ.extend (p k))), h0, hn]; simp

private theorem locally_segment (hs : IsOpen s) {x : E} (hx : x ∈ s) :
    ∀ᶠ y in 𝓝 x, segment ℝ x y ⊆ s := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hs x hx
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy using
    ((convex_ball x r).segment_subset (mem_ball_self hr) hy).trans hsub

/-- **Piecewise differentiable paths in open connected domains.** If $a$ and $b$ belong to an
open preconnected subset $U$ of a real normed space, then a path in $U$ joins $a$ to $b$ and is
continuously differentiable on the closed pieces of a finite subdivision of $[0,1]$. The two
points may coincide and the path may stop.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.3;
posed as an exercise preceding Prop. 9.3.3, p. 83. The source uses Euclidean spaces and
piecewise nonzero velocity; the normed-space version with possible stops on $[0,1]$ is derived
here. -/
theorem exists_isPiecewiseC1_path_of_isPreconnected (hs : IsOpen s) (hc : IsPreconnected s)
    (ha : a ∈ s) (hb : b ∈ s) : ∃ γ : Path a b, γ.IsPiecewiseC1 ∧ range γ ⊆ s := by
  apply hc.induction₂ (fun x y => ∃ γ : Path x y, γ.IsPiecewiseC1 ∧ range γ ⊆ s) _ _ _ ha hb
  · intro x hx
    filter_upwards [(locally_segment hs hx).filter_mono nhdsWithin_le_nhds] with y hy
    exact ⟨Path.segment x y, Path.isPiecewiseC1_segment _ _,
      by simpa only [Path.range_segment] using hy⟩
  · rintro x y z _ _ _ ⟨p, hpc, hps⟩ ⟨q, hqc, hqs⟩
    exact ⟨p.trans q, hpc.trans hqc, by simpa only [Path.trans_range] using union_subset hps hqs⟩
  · rintro x y _ _ ⟨p, hpc, hps⟩
    exact ⟨p.symm, hpc.symm, by simpa only [Path.symm_range] using hps⟩

/-- **Path independence and existence of a potential.** Let $U$ be an open subset of a real
normed space and $\omega$ a continuous field of continuous real-valued linear functionals on $U$.
Its line integrals along any two piecewise $C^1$ paths in $U$ with the same endpoints agree if
and only if some real function $F$ is $C^1$ on $U$ and satisfies $DF(x)=\omega(x)$ throughout
$U$. Paths use $[0,1]$ with finitely many closed pieces, and their velocities may vanish; the
integral pairs the form with the velocity. No connectedness of $U$ is needed: the potential is
built separately on each path component of $U$, which is open.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.3, Proposition 9.3.3,
pp. 84–85. The source's path connected Euclidean domain is the special case; the source also uses
arbitrary compact parameter intervals and nonzero velocities on each piece. The real normed-space
version for arbitrary open domains, allowing zero velocity on $[0,1]$, is derived here. -/
theorem pathIndependent_iff_exists_potential (hs : IsOpen s) (hω : ContinuousOn ω s) :
    (∀ ⦃x y : E⦄ (p q : Path x y), p.IsPiecewiseC1 → q.IsPiecewiseC1 →
      range p ⊆ s → range q ⊆ s → curveIntegral ω p = curveIntegral ω q) ↔
    ∃ F : E → ℝ, ContDiffOn ℝ 1 F s ∧ ∀ x ∈ s, HasFDerivAt F (ω x) x := by
  classical
  constructor
  · intro hind
    obtain he | ⟨a, ha⟩ := s.eq_empty_or_nonempty
    · exact ⟨fun _ => 0, contDiffOn_const, by simp [he]⟩
    have : Nonempty E := ⟨a⟩
    let base (x : E) : E := Classical.epsilon (· ∈ pathComponentIn s x)
    have hbase (x : E) (hx : x ∈ s) : base x ∈ pathComponentIn s x :=
      Classical.epsilon_spec ⟨x, mem_pathComponentIn_self hx⟩
    have hcomp (x : E) (hx : x ∈ s) :
        ∃ γ : Path (base x) x, γ.IsPiecewiseC1 ∧ range γ ⊆ s := by
      obtain ⟨γ, hγ, hγs⟩ := exists_isPiecewiseC1_path_of_isPreconnected
        (hs.pathComponentIn x) (isPathConnected_pathComponentIn hx).isConnected.isPreconnected
        (hbase x hx) (mem_pathComponentIn_self hx)
      exact ⟨γ, hγ, hγs.trans pathComponentIn_subset⟩
    choose path hpC hps using hcomp
    let F (x : E) : ℝ := if hx : x ∈ s then curveIntegral ω (path x hx) else 0
    have hD (x : E) (hx : x ∈ s) : HasFDerivAt F (ω x) x := by
      have hω' : ∀ᶠ z in 𝓝 x, ContinuousAt ω z := by
        filter_upwards [hs.mem_nhds hx] with z hz using (hω z hz).continuousAt (hs.mem_nhds hz)
      have hline := HasFDerivAt.curveIntegral_segment_source' hω'
      have hsum : HasFDerivAt (fun y => F x + curveIntegral ω (Path.segment x y)) (ω x) x :=
        HasFDerivAt.const_add (F x) hline
      apply hsum.congr_of_eventuallyEq
      filter_upwards [locally_segment hs hx, hs.mem_nhds hx] with y hseg hy
      let q := Path.segment x y
      have hqs : range q ⊆ s := by simpa [q, Path.range_segment] using hseg
      have hqC : q.IsPiecewiseC1 := Path.isPiecewiseC1_segment _ _
      have hyx : y ∈ pathComponentIn s x :=
        ((convex_segment x y).isPathConnected ⟨x, left_mem_segment ℝ x y⟩).subset_pathComponentIn
          (left_mem_segment ℝ x y) hseg (right_mem_segment ℝ x y)
      have hb : base y = base x := by
        change Classical.epsilon (· ∈ pathComponentIn s y) =
          Classical.epsilon (· ∈ pathComponentIn s x)
        rw [pathComponentIn_congr hyx]
      obtain ⟨p, hp, hps', hpF⟩ : ∃ p : Path (base x) y, p.IsPiecewiseC1 ∧ range p ⊆ s ∧
          curveIntegral ω p = F y := by
        rw [← hb]; exact ⟨path y hy, hpC y hy, hps y hy, by simp [F, hy]⟩
      have htrans := hind p ((path x hx).trans q) hp ((hpC x hx).trans hqC)
        hps' (by rw [Path.trans_range]; exact union_subset (hps x hx) hqs)
      rw [curveIntegral_trans (curveIntegrable_of_isPiecewiseC1 (hpC x hx) (hps x hx) hω)
        (curveIntegrable_of_isPiecewiseC1 hqC hqs hω), hpF] at htrans
      rw [htrans]
      simp [F, hx, q]
    refine ⟨F, ?_, hD⟩
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hs).2
    refine ⟨fun x hx => (hD x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.mpr (hω.congr fun x hx => (hD x hx).fderiv)
  · rintro ⟨F, _, hF⟩ x y p q hp hq hps hqs
    exact (curveIntegral_eq_sub_of_isPiecewiseC1 hp hps hω hF).trans
      (curveIntegral_eq_sub_of_isPiecewiseC1 hq hqs hω hF).symm

/-- **Closed-path criterion for a potential.** Let $U$ be an open subset of a real normed
space, and let $\omega$ be a continuous field of continuous real-valued linear functionals
on $U$. Its integral around every closed piecewise $C^1$ path in $U$ is zero if and only if a
real $C^1$ function on $U$ has Fréchet derivative $\omega$ at every point of $U$. Paths use
$[0,1]$ with finitely many closed pieces, velocities may vanish, and the integral pairs the form
with the velocity. No connectedness of $U$ is needed.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.3, Proposition 9.3.4,
pp. 85–86. The source's path connected Euclidean domain is the special case; the source also uses
general compact parameter intervals and nonzero velocities on each piece. The normed-space version
for arbitrary open domains, allowing zero velocity on $[0,1]$, is derived here. -/
theorem closed_path_integrals_zero_iff_exists_potential (hs : IsOpen s) (hω : ContinuousOn ω s) :
    (∀ ⦃x : E⦄ (p : Path x x), p.IsPiecewiseC1 → range p ⊆ s → curveIntegral ω p = 0) ↔
    ∃ F : E → ℝ, ContDiffOn ℝ 1 F s ∧ ∀ x ∈ s, HasFDerivAt F (ω x) x := by
  constructor
  · intro hzero
    apply (pathIndependent_iff_exists_potential hs hω).mp
    intro x y p q hp hq hps hqs
    have hq's : range q.symm ⊆ s := by simpa only [Path.symm_range] using hqs
    have hz := hzero (p.trans q.symm) (hp.trans hq.symm)
      (by rw [Path.trans_range]; exact union_subset hps hq's)
    rw [curveIntegral_trans (curveIntegrable_of_isPiecewiseC1 hp hps hω)
      (curveIntegrable_of_isPiecewiseC1 hq.symm hq's hω), curveIntegral_symm] at hz
    linarith
  · rintro ⟨F, _, hF⟩ x p hp hps
    rw [curveIntegral_eq_sub_of_isPiecewiseC1 hp hps hω hF, sub_self]
