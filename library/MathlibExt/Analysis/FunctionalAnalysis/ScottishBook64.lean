/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Separation of convex sets at positive distance

`convexBodiesSeparatedByHyperplane` gives a nonzero continuous linear functional that
separates two nonempty convex sets at positive distance in a real seminormed space. Mazur's
setting of convex bodies (closed, bounded, with nonempty interior) in a real Banach space is a
special case.
-/

@[expose] public section

namespace MathlibExt.Analysis.FunctionalAnalysis.ScottishBook64Wanted

/--
**Separation of convex sets at positive distance.** Let $E$ be a real seminormed space and let
$A, B \subseteq E$ be nonempty convex sets. If there is $\varepsilon > 0$ with
$\operatorname{dist}(a, b) \ge \varepsilon$ for all $a \in A$ and $b \in B$, then there are a
nonzero continuous linear functional $F : E \to \mathbb{R}$ and a constant $c \in \mathbb{R}$ with
$F(a) \le c$ for all $a \in A$ and $c \le F(b)$ for all $b \in B$.

Mazur's Problem 64 is the special case in which $E$ is a real Banach space and $A, B$ are
convex bodies, that is, convex, closed and bounded sets with nonempty interior.

Source: S. Mazur, Problem 64 of the Scottish
Book; the theorem is true, as recorded in the typescript Ad 64
(Eidelheit, January 11, 1936), which gives the stronger statement that
separation holds even for non-disjoint bodies with no common interior
points. The positive-distance case follows from standard Hahn–Banach
separation, applied to the open convex $\varepsilon$-thickening of $A$ and to $B$.
-/
theorem convexBodiesSeparatedByHyperplane :
    ∀ (E : Type) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      (A B : Set E),
      Convex ℝ A → A.Nonempty →
      Convex ℝ B → B.Nonempty →
      (∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ A, ∀ b ∈ B, ε ≤ dist a b) →
      ∃ (F : E →L[ℝ] ℝ) (c : ℝ), F ≠ 0 ∧
        (∀ a ∈ A, F a ≤ c) ∧ (∀ b ∈ B, c ≤ F b) := by
  intro E _ _ A B hA ⟨a₀, ha₀⟩ hB ⟨b₀, hb₀⟩ ⟨ε, hε, hdist⟩
  have hdisj : Disjoint (Metric.thickening ε A) B := by
    refine Set.disjoint_left.mpr fun x hx hxB => ?_
    obtain ⟨a, ha, hxa⟩ := Metric.mem_thickening_iff.mp hx
    have := hdist a ha x hxB
    rw [dist_comm] at this
    linarith
  obtain ⟨f, u, hfA, hfB⟩ :=
    geometric_hahn_banach_open (hA.thickening ε) Metric.isOpen_thickening hB hdisj
  refine ⟨f, u, fun hf => ?_, fun a ha => (hfA a (Metric.self_subset_thickening hε A ha)).le,
    hfB⟩
  have h1 := hfA a₀ (Metric.self_subset_thickening hε A ha₀)
  have h2 := hfB b₀ hb₀
  simp [hf] at h1 h2
  linarith

end MathlibExt.Analysis.FunctionalAnalysis.ScottishBook64Wanted
