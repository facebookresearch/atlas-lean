/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Norm-dominated continuous modifications near a singular set

The cutoff vanishes on a whole neighborhood of the singular set, not just on the set
itself. This is why the original function needs no boundedness assumption near its
singularities.
-/

public section

open Filter Set Metric Topology

namespace Function

/-- **Continuous modification near a closed set without increasing the norm.**
Let $X$ be a normal space, $E$ a real normed vector space, and $S$ an arbitrary subset
of $X$. Suppose $Z$ is closed, $U$ is open with $Z\subseteq U$, and $f:X\to E$ is
continuous on $S\setminus Z$. There exists $g:X\to E$ continuous on $S$ that agrees with
$f$ outside $U$, satisfies $\lVert g(x)\rVert\le\lVert f(x)\rVert$ throughout $X$,
and vanishes on an open neighborhood of $Z$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.2, Exercise 3.2.18, p. 129, https://www.jirka.org/ra/. The exercise concerns a single point
of a real interval; the closed-set and normed-space formulation with neighborhood vanishing is
derived here. -/
theorem exists_continuousOn_cutoff_of_closed {X E : Type*} [TopologicalSpace X] [NormalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S Z U : Set X} {f : X → E}
    (hc : IsClosed Z) (ho : IsOpen U) (hz : Z ⊆ U) (hf : ContinuousOn f (S \ Z)) :
    ∃ g : X → E, ContinuousOn g S ∧ EqOn g f Uᶜ ∧ (∀ x, ‖g x‖ ≤ ‖f x‖) ∧
      ∃ V : Set X, IsOpen V ∧ Z ⊆ V ∧ EqOn g 0 V := by
  obtain ⟨V, hV, hZV, hcl⟩ := normal_exists_closure_subset hc ho hz
  obtain ⟨φ, h₀, h₁, hφ⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    ho.isClosed_compl (disjoint_compl_right_iff_subset.mpr hcl)
  let g (x : X) := φ x • f x
  have hzero : EqOn g 0 V := fun x hx ↦ by
    change φ x • f x = 0
    rw [show φ x = 0 from h₀ (subset_closure hx), zero_smul]
  refine ⟨g, ?_, ?_, ?_, V, hV, hZV, hzero⟩
  · intro x hx
    by_cases hzx : x ∈ Z
    · exact continuousWithinAt_const.congr_of_eventuallyEq_of_mem
        (mem_of_superset (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds (hZV hzx))) hzero) hx
    · apply (continuousWithinAt_inter (hc.isOpen_compl.mem_nhds hzx)).mp
      exact φ.continuous.continuousWithinAt.smul (hf x ⟨hx, hzx⟩)
  · intro x hx
    change φ x • f x = f x
    rw [show φ x = 1 from h₁ hx, one_smul]
  · intro x
    have h := hφ x
    simpa [g, norm_smul, Real.norm_eq_abs, abs_of_nonneg h.1] using
      mul_le_mul_of_nonneg_right h.2 (norm_nonneg (f x))

/-- **Dominated continuous modification of a punctured real interval.**
Suppose a real function $f$ on $[-1,1]$ is continuous off zero. For any $0<\varepsilon<1$
there exists a real function $g$ continuous on $[-1,1]$ that equals $f$ on both
$[-1,-\varepsilon]$ and $[\varepsilon,1]$ and satisfies $|g(x)|\le |f(x)|$ at every
point of $[-1,1]$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.2, Exercise 3.2.18, p. 129, https://www.jirka.org/ra/. -/
theorem exists_continuousOn_interval_eq_away_abs_le {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1 \ {0})) {ε : ℝ} (he : ε ∈ Ioo 0 1) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc (-1) 1) ∧ EqOn f g (Icc (-1) (-ε) ∪ Icc ε 1) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, |g x| ≤ |f x| := by
  have hsub : ({0} : Set ℝ) ⊆ Ioo (-ε) ε := by
    simpa only [singleton_subset_iff, mem_Ioo] using And.intro (neg_lt_zero.mpr he.1) he.1
  obtain ⟨g, hg, heq, hdom, _⟩ := exists_continuousOn_cutoff_of_closed (U := Ioo (-ε) ε)
    isClosed_singleton isOpen_Ioo hsub hf
  have hout : Icc (-1) (-ε) ∪ Icc ε 1 ⊆ (Ioo (-ε) ε)ᶜ := by
    rintro x (hx | hx) hy
    · exact hx.2.not_gt hy.1
    · exact hx.1.not_gt hy.2
  exact ⟨g, hg, heq.symm.mono hout, fun x _ ↦ by simpa only [Real.norm_eq_abs] using hdom x⟩

/-- **Continuous modifications that eventually agree off a puncture.**
Let $p$ be a point of a metric space $X$, let $S\subseteq X$, and let $f:X\to E$ take
values in a real normed vector space. If $f$ is continuous on $S\setminus\{p\}$, there
is a sequence of maps $g_n:X\to E$ continuous on $S$, each vanishing at $p$ and satisfying
$\lVert g_n(x)\rVert\le\lVert f(x)\rVert$ on $X$. For each $x\ne p$, all sufficiently
large $n$ satisfy $g_n(x)=f(x)$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.2, Exercise 3.2.18, p. 129, https://www.jirka.org/ra/. The exercise asks for one modification
at a prescribed scale; the sequence with eventual pointwise equality on a metric domain is
derived here. -/
theorem exists_continuousOn_cutoffs_eventually_eq_off_point {X E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : X} {S : Set X} {f : X → E}
    (hf : ContinuousOn f (S \ {p})) :
    ∃ g : ℕ → X → E, (∀ n, ContinuousOn (g n) S) ∧ (∀ n x, ‖g n x‖ ≤ ‖f x‖) ∧
      (∀ n, g n p = 0) ∧ ∀ x ≠ p, ∀ᶠ n in atTop, g n x = f x := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hpos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have H (n : ℕ) := exists_continuousOn_cutoff_of_closed (U := ball p (r n)) isClosed_singleton
    isOpen_ball (singleton_subset_iff.mpr (mem_ball_self (hpos n))) hf
  choose g hg heq hd V hV hinc hzero using H
  refine ⟨g, hg, hd, fun n ↦ hzero n (hinc n (mem_singleton p)), ?_⟩
  intro x hx
  filter_upwards [hlim.eventually_lt_const (dist_pos.mpr hx)] with n hn
  exact heq n (by simpa only [mem_compl_iff, mem_ball, not_lt] using hn.le)

end Function
