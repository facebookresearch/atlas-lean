/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Uniform bounds on an open set from pointwise bounds

In a Baire space, the closed sets $\{x : |f_n(x)|\le k \text{ for all } n\}$ cover the space when
the continuous functions $f_n$ are pointwise bounded, so one of them has nonempty interior.
For continuous functions on the real line converging at every point this gives an interval on
which the whole sequence is uniformly bounded.
-/

public section

open Set Filter Topology

namespace BaireLocalBound

/-- **A pointwise bounded family of continuous functions is uniformly bounded on an open set.**
Let $X$ be a nonempty Baire space and $(f_n)$ a sequence of continuous real functions on $X$ with
$\sup_n|f_n(x)|<\infty$ for every $x$. Then there are a nonempty open set $U$ and $M$ with
$|f_n(x)|\le M$ for all $n$ and all $x\in U$.

Source: proved here. See also R. F. Bass, *Real Analysis for Graduate Students*, v5.0, Exercise
18.10, hint p. 450 (not read; unverified). -/
theorem exists_isOpen_forall_abs_le {X : Type*} [TopologicalSpace X] [BaireSpace X]
    [Nonempty X] {f : ℕ → X → ℝ} (hf : ∀ n, Continuous (f n))
    (hb : ∀ x, ∃ C, ∀ n, |f n x| ≤ C) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∃ M, ∀ x ∈ U, ∀ n, |f n x| ≤ M := by
  let A : ℕ → Set X := fun k ↦ {x | ∀ n, |f n x| ≤ k}
  have hA : ∀ k, IsClosed (A k) := fun k ↦ by
    simp only [A, ofPred_forall]
    exact isClosed_iInter fun n ↦ isClosed_le ((hf n).abs) continuous_const
  have hU : ⋃ k, A k = univ := by
    refine eq_univ_of_forall fun x ↦ mem_iUnion.mpr ?_
    obtain ⟨C, hC⟩ := hb x
    obtain ⟨k, hk⟩ := exists_nat_ge C
    exact ⟨k, fun n ↦ (hC n).trans hk⟩
  obtain ⟨k, hk⟩ := nonempty_interior_of_iUnion_of_closed hA hU
  exact ⟨interior (A k), isOpen_interior, hk, k, fun x hx n ↦ interior_subset hx n⟩

/-- **Continuous functions converging everywhere are uniformly bounded on an interval.** If
continuous real functions $f_n$ on $\mathbb R$ converge pointwise everywhere, then some open
interval $(a,b)$ with $a<b$ carries a single bound $M$: $|f_n(x)|\le M$ for every $n$ and every
$x\in(a,b)$.

Source: posed as Exercise 18.10 in R. F. Bass, *Real Analysis for Graduate Students*, version 5.0,
p. 194 (not read; unverified). The proof goes through the Baire-space statement above. -/
theorem exists_Ioo_forall_abs_le {f : ℕ → ℝ → ℝ} (hf : ∀ n, Continuous (f n))
    (hlim : ∀ x, ∃ l, Tendsto (fun n ↦ f n x) atTop (𝓝 l)) :
    ∃ a b M : ℝ, a < b ∧ ∀ x ∈ Ioo a b, ∀ n, |f n x| ≤ M := by
  have hb : ∀ x, ∃ C, ∀ n, |f n x| ≤ C := fun x ↦ by
    obtain ⟨l, hl⟩ := hlim x
    have hB : Bornology.IsBounded (range fun n ↦ f n x) :=
      Metric.isBounded_range_of_tendsto (fun n ↦ f n x) hl
    obtain ⟨C, hC⟩ := hB.subset_closedBall 0
    refine ⟨C, fun n ↦ ?_⟩
    have := hC (mem_range_self n)
    rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
  obtain ⟨U, hUo, ⟨x, hx⟩, M, hM⟩ := exists_isOpen_forall_abs_le hf hb
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hx
  refine ⟨x - ε, x + ε, M, by linarith, fun y hy n ↦ hM y (hball ?_) n⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1, hy.2]

end BaireLocalBound
