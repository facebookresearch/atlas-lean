/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tests for local `L^p` membership

A function `f` is locally in `L^p` on a set `Ω` when it is in `L^p` of every compact subset of `Ω`.
For `0 < p < ∞` and for `f` almost everywhere strongly measurable on `Ω`, this says that the
integral of the `p`-th power of the norm of `f` is finite on every compact subset of `Ω`. On the
whole of `ℝⁿ`, for `1 ≤ p < ∞` and for `f` almost everywhere strongly measurable, it is enough to
test the balls centred at the origin, and then the integral is finite on every bounded Lebesgue
measurable set. No uniform bound over the test sets is required.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace MathlibExt.MeasureTheory.Function.LocalLpMembership

variable {X ε : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace ε]
  [ContinuousENorm ε]

/-- **Local $L^p$ membership.** The function $f$ belongs to $L^p_{\rm loc}(\Omega)$ for the measure
$\mu$ when, for every compact $K \subseteq \Omega$, it belongs to $L^p(K)$ for the restriction of
$\mu$ to $K$. -/
def MemLpLoc (f : X → ε) (p : ℝ≥0∞) (Ω : Set X) (μ : Measure X) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → MemLp f p (μ.restrict K)

/-- **Local $L^p$ membership by finite integrals.** Let $0 < p < \infty$ and let $f$ be almost
everywhere strongly measurable on $\Omega$. Then $f \in L^p_{\rm loc}(\Omega)$ if and only if
$\int_K \|f\|^p\,d\mu < \infty$ for every compact $K \subseteq \Omega$. -/
theorem memLpLoc_iff_lintegral_lt_top {f : X → ε} {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    {Ω : Set X} {μ : Measure X} (hf : AEStronglyMeasurable f (μ.restrict Ω)) :
    MemLpLoc f p Ω μ ↔ ∀ K ⊆ Ω, IsCompact K → ∫⁻ x in K, ‖f x‖ₑ ^ p.toReal ∂μ < ∞ := by
  refine forall₃_congr fun K hK _ => ?_
  exact eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp₀ hp
    (hf.mono_measure (Measure.restrict_mono_set μ hK))

/-- **Compact and bounded-set tests for local $L^p$.** Fix $n \ge 1$ and $1 \le p < \infty$, and
let $f$ be a Lebesgue measurable function on $\mathbb R^n$ (almost everywhere strongly measurable
for Lebesgue measure; for real or complex values this is Lebesgue measurability). The following
are equivalent:

1. $f \in L^p_{\rm loc}(\mathbb R^n)$, that is, $\int_K |f|^p\,dx < \infty$ for every compact
   $K \subseteq \mathbb R^n$;
2. $\int_{B(0,R)} |f|^p\,dx < \infty$ for each $0 < R < \infty$, where $B(0,R)$ is the open
   Euclidean ball;
3. $\int_A |f|^p\,dx < \infty$ for each bounded Lebesgue measurable $A \subseteq \mathbb R^n$.

The proof does not use $n \ge 1$, which is part of the setting.

Source: Juha Kinnunen, *Real Analysis* (Aalto University, 2026; 153-page author PDF, SHA-256
prefix `c0d0ddb237bb`), §1.8, Remarks 1.64(3–4), p. 32; Definition 1.62 and Example 1.63(4),
p. 31. -/
theorem memLpLoc_univ_tfae {n : ℕ} (_hn : 1 ≤ n) {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp : p ≠ ∞)
    {f : EuclideanSpace ℝ (Fin n) → ε} (hf : AEStronglyMeasurable f volume) :
    List.TFAE [
      MemLpLoc f p univ volume,
      ∀ R : ℝ, 0 < R → ∫⁻ x in ball 0 R, ‖f x‖ₑ ^ p.toReal < ∞,
      ∀ A : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded A → NullMeasurableSet A volume →
        ∫⁻ x in A, ‖f x‖ₑ ^ p.toReal < ∞] := by
  rw [memLpLoc_iff_lintegral_lt_top (one_pos.trans_le hp₁).ne' hp hf.restrict]
  tfae_have 1 → 2 := fun h R _ =>
    (lintegral_mono_set ball_subset_closedBall).trans_lt
      (h _ (subset_univ _) (isCompact_closedBall 0 R))
  tfae_have 2 → 3 := fun h A hA _ => by
    obtain ⟨R, hR, hAR⟩ := hA.subset_ball_lt 0 0
    exact (lintegral_mono_set hAR).trans_lt (h R hR)
  tfae_have 3 → 1 := fun h K _ hK => h K hK.isBounded hK.measurableSet.nullMeasurableSet
  tfae_finish

end MathlibExt.MeasureTheory.Function.LocalLpMembership
