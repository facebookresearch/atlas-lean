/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.OuterMeasure
import MathlibExt.MeasureTheory.Function.LpPointwiseLimits

/-!
# Uniform convergence off a single null set from essential-supremum convergence

For an outer measure $\mu$ on $\mathbb{R}^n$ and a set $A$ measurable for it, a sequence that
converges in $L^\infty(A, \mu)$ converges uniformly on $A$ off one $\mu$-null set.

## Main results

* `MathlibExt.MeasureTheory.exists_null_tendstoUniformlyOn_diff_of_tendsto_eLpNorm_top`.

## References

* The repository page [Uniform convergence off a single null set from essential-supremum convergence](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/MeasureTheory/lp-spaces/essential-supremum/norm-limits-and-endpoint-counterexamples/uniform-convergence-off-a-single-null-set.md),
  which credits [J. Kinnunen, *Real Analysis* (§1.5, Remark 1.52, p. 26; proof of Theorem 1.51,
  pp. 25–26; Lemma 1.44, pp. 22–23)][kinnunen2026real] (not read; unverified).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace MathlibExt.MeasureTheory

/-- **Uniform convergence off a single null set from essential-supremum convergence.** Let
$\mu$ be an outer measure on $\mathbb{R}^n$, let $A \subseteq \mathbb{R}^n$ be $\mu$-measurable in
the sense of Carathéodory, and write $\|\cdot\|_{L^\infty(A, \mu)}$ for the essential supremum
norm on $A$ for the measure that $\mu$ induces on its Carathéodory-measurable sets. Let
$f_0, f_1, \ldots$ and $g$ be real functions on $\mathbb{R}^n$ that represent elements of
$L^\infty(A, \mu)$: each is measurable up to a null set of $A$ (almost everywhere strongly
measurable for that measure restricted to $A$) and has finite norm $\|\cdot\|_{L^\infty(A, \mu)}$.
If $\|f_k - g\|_{L^\infty(A, \mu)} \to 0$, there is one set $N \subseteq A$ with $\mu(N) = 0$ such
that $f_k \to g$ uniformly on $A \setminus N$: for every $\varepsilon > 0$ there is $k_0$ with
$|f_k(x) - g(x)| < \varepsilon$ for all $k \ge k_0$ and all $x \in A \setminus N$. In particular
$f_k(x) \to g(x)$ for $\mu$-almost every $x \in A$.

This specializes `MeasureTheory.exists_null_tendstoUniformlyOn_of_tendsto_lpNorm_top` to the
measure induced by $\mu$, restricted to $A$.

Source: Derived here from the [Uniform convergence off a single null set from essential-supremum convergence](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/MeasureTheory/lp-spaces/essential-supremum/norm-limits-and-endpoint-counterexamples/uniform-convergence-off-a-single-null-set.md),
which credits [J. Kinnunen, *Real Analysis* (§1.5, Remark 1.52, p. 26)][kinnunen2026real]
(not read; unverified). -/
theorem exists_null_tendstoUniformlyOn_diff_of_tendsto_eLpNorm_top {n : ℕ}
    (μ : OuterMeasure (EuclideanSpace ℝ (Fin n))) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : μ.IsCaratheodory A) {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ k, MemLp (f k) ∞ ((@OuterMeasure.toMeasure _ μ.caratheodory μ le_rfl).restrict A))
    (hg : MemLp g ∞ ((@OuterMeasure.toMeasure _ μ.caratheodory μ le_rfl).restrict A))
    (h : Tendsto (fun k => eLpNorm (f k - g) ∞
      ((@OuterMeasure.toMeasure _ μ.caratheodory μ le_rfl).restrict A)) atTop (𝓝 0)) :
    ∃ N ⊆ A, μ N = 0 ∧ TendstoUniformlyOn f g atTop (A \ N) ∧
      ∀ᵐ x ∂((@OuterMeasure.toMeasure _ μ.caratheodory μ le_rfl).restrict A),
        Tendsto (fun k => f k x) atTop (𝓝 (g x)) := by
  let m : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := μ.caratheodory
  set ν : Measure (EuclideanSpace ℝ (Fin n)) := μ.toMeasure le_rfl
  have hAm : MeasurableSet A := hA
  have hdiff : ∀ k, MemLp (f k - g) ∞ (ν.restrict A) := fun k => (hf k).sub hg
  -- The real-valued norms tend to `0` as well: main's general theorem is stated with them.
  have hlp : Tendsto (fun k => lpNorm (f k - g) ∞ (ν.restrict A)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simpa [Function.comp_def, lpNorm] using this
  obtain ⟨N₀, hN₀m, hN₀, hunif⟩ :=
    exists_null_tendstoUniformlyOn_of_tendsto_lpNorm_top hdiff hlp
  refine ⟨A ∩ N₀, inter_subset_left, ?_, ?_, ?_⟩
  · -- `A ∩ N₀` is measurable, so its outer measure is its induced measure, which is `0`.
    have h1 : ν (N₀ ∩ A) = 0 := by rwa [Measure.restrict_apply hN₀m] at hN₀
    have h2 : ν (A ∩ N₀) = μ (A ∩ N₀) := toMeasure_apply μ le_rfl (hAm.inter hN₀m)
    rw [← h2, inter_comm]
    exact h1
  · refine hunif.mono ?_
    intro x hx hxN
    exact hx.2 ⟨hx.1, hxN⟩
  · have hae : ∀ᵐ x ∂(ν.restrict A), x ∉ N₀ := by
      rw [ae_iff]
      simpa using hN₀
    filter_upwards [hae] with x hx
    exact hunif.tendsto_at hx

end MathlibExt.MeasureTheory
