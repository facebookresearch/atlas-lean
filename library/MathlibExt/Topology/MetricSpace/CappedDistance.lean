/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Capping distances without changing sequence limits

Capping at a positive constant changes large distances but not small ones. It makes every
set bounded, even when the original topology has sequences escaping every compact set.
-/

@[expose] public section

open Filter Set Topology Metric

namespace MetricSpace

variable {X : Type*}

/-- **The metric obtained by capping distances.**
Given a metric $d$ on a set $X$ and a positive real constant $C$, the capped metric on
$X$ assigns distance $\min\{C,d(x,y)\}$ to $x,y\in X$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§7.3, Exercise 7.3.2(a), p. 277, https://www.jirka.org/ra/. The exercise takes $C=1$ and the
usual real metric; the construction for any metric and positive cap is derived here. -/
@[instance_reducible] noncomputable def capped (d : MetricSpace X) (C : ℝ) (hC : 0 < C) :
    MetricSpace X := by
  letI := d
  exact { dist := fun x y ↦ min C (dist x y)
          dist_self := fun x ↦ by simp [hC.le]
          dist_comm := fun x y ↦ by rw [dist_comm]
          dist_triangle := fun x y z ↦ by
            by_cases hxy : C ≤ dist x y
            · rw [min_eq_left hxy]
              exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min hC.le dist_nonneg))
            by_cases hyz : C ≤ dist y z
            · rw [min_eq_left hyz]
              exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min hC.le dist_nonneg))
            · rw [min_eq_right (le_of_not_ge hxy), min_eq_right (le_of_not_ge hyz)]
              exact (min_le_right _ _).trans (dist_triangle x y z)
          eq_of_dist_eq_zero := fun {x y} h ↦ by
            change min C (dist x y) = 0 at h
            rcases le_total C (dist x y) with hc | hc
            · exact False.elim (hC.ne' ((min_eq_left hc).symm.trans h))
            · exact dist_eq_zero.mp ((min_eq_right hc).symm.trans h) }

/-- **Preservation of sequence limits under a positive distance cap.**
Let $d$ be a metric on $X$ and $C>0$ real. For a sequence $(u_n)_{n\ge0}$ in $X$ and a
point $a\in X$, convergence to $a$ for the metric $\min\{C,d\}$ is equivalent to
convergence to $a$ for $d$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§7.3, Exercise 7.3.2(b), p. 277, https://www.jirka.org/ra/. Part (b) asks whether convergence is
preserved for the real line capped at one. The common-limit statement for any metric and
positive cap is derived here. -/
theorem tendsto_capped_iff (d : MetricSpace X) (C : ℝ) (hC : 0 < C) (u : ℕ → X) (a : X) :
    Tendsto u atTop (@nhds _ (d.capped C hC).toUniformSpace.toTopologicalSpace a) ↔
      Tendsto u atTop (@nhds _ d.toUniformSpace.toTopologicalSpace a) := by
  let _ := d
  rw [@Metric.tendsto_atTop _ _ (d.capped C hC).toPseudoMetricSpace, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (min C ε) (lt_min hC hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hh : min C (dist (u n) a) < min C ε := hN n hn
    obtain ⟨hc, he⟩ := lt_min_iff.mp hh
    have hsmall := (min_lt_iff.mp hc).resolve_left (lt_irrefl _)
    rwa [min_eq_right hsmall.le] at he
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn ↦ (min_le_right C _).trans_lt (hN n hn)⟩

/-- **Every subset is bounded for the capped metric.**
Let $d$ be a metric on $X$ and $C>0$ real. Each subset $S\subseteq X$ is bounded in the
metric $\min\{C,d\}$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§7.3, Exercise 7.3.2(c), p. 277, https://www.jirka.org/ra/. The exercise asks for a bounded
sequence in a capped real metric; boundedness of every subset for any positive cap is derived
here. -/
theorem isBounded_capped (d : MetricSpace X) (C : ℝ) (hC : 0 < C) (s : Set X) :
    @Bornology.IsBounded X (d.capped C hC).toBornology s := by
  apply (@Metric.isBounded_iff X (d.capped C hC).toPseudoMetricSpace s).mpr
  exact ⟨C, fun _ _ _ _ ↦ min_le_left _ _⟩

/-- **A bounded sequence without a convergent subsequence in the capped real line.**
Equip $\mathbb R$ with distance $\min\{1,|x-y|\}$. There is a sequence $(u_n)_{n\ge0}$
with bounded range for this metric such that no subsequence selected by strictly increasing
indices converges to any real point for this metric.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§7.3, Exercise 7.3.2(c), p. 277, https://www.jirka.org/ra/. The witness given by the natural
numbers is derived here. -/
theorem exists_bounded_no_convergent_subsequence_capped_real :
    ∃ u : ℕ → ℝ, @Bornology.IsBounded ℝ (Real.metricSpace.capped 1 zero_lt_one).toBornology
      (range u) ∧ ¬ ∃ (a : ℝ) (i : ℕ → ℕ), StrictMono i ∧ Tendsto (u ∘ i) atTop
        (@nhds _ (Real.metricSpace.capped 1 zero_lt_one).toUniformSpace.toTopologicalSpace a) := by
  refine ⟨(Nat.cast : ℕ → ℝ), isBounded_capped _ _ _ _, ?_⟩
  rintro ⟨a, i, hi, he⟩
  have ho := (tendsto_capped_iff Real.metricSpace 1 zero_lt_one _ _).mp he
  exact not_tendsto_atTop_of_tendsto_nhds ho (tendsto_natCast_atTop_atTop.comp hi.tendsto_atTop)

end MetricSpace
