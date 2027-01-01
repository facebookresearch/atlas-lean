/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Semicontinuity.Defs
public import MathlibExt.Analysis.Convex.EpsilonSubdifferential
import MathlibExt.Analysis.Convex.FenchelMoreau
import Mathlib.Tactic.Linarith

/-!
# Existence of ε-subgradients

The Fenchel–Moreau representation provides an affine minorant whose value at a given
point of the effective domain is within any prescribed positive error of the function value.
-/

namespace MathlibExt.Analysis.Convex.EpsilonSubdifferential

open MathlibExt.Analysis.Convex.FenchelMoreau

/-- **Existence of $\varepsilon$-subgradients of a lower semicontinuous convex function.**
Let $f$ be a lower semicontinuous function on a real normed space with convex epigraph and
values in $(-\infty,+\infty]$, not identically $+\infty$. At every point $x$ where $f(x)$ is
finite, the set $\partial_\varepsilon f(x)$ is nonempty for every $\varepsilon>0$.

Source: [A. Brøndsted and R. T. Rockafellar, *On the subdifferentiability of convex functions*
(§3, after (3.1), p. 608)][brondsted1965subdifferentiability]. -/
public theorem epsilonSubdifferential_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hdom : ∃ y, f y ≠ ⊤) (hbot : ∀ y, f y ≠ ⊥)
    {x : E} (hx : f x < ⊤) {ε : ℝ} (hε : 0 < ε) : (epsilonSubdifferential f x ε).Nonempty := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨_, (EReal.coe_toReal hx.ne (hbot x)).symm⟩
  have hgap : ((r - ε : ℝ) : EReal) < f x := by
    rw [hr, EReal.coe_lt_coe_iff]
    exact sub_lt_self r hε
  rw [fenchel_moreau hconv hlsc hdom hbot x] at hgap
  obtain ⟨L, hL⟩ := lt_iSup_iff.mp hgap
  refine ⟨L, hbot x, hx.ne, fun z => ?_⟩
  by_cases hz : f z = ⊤
  · rw [hz]
    exact le_top
  have hyoung : (L z : EReal) - f z ≤ fenchelConj f L :=
    le_iSup (fun y => (L y : EReal) - f y) z
  have hbound := hL.trans_le (EReal.sub_le_sub (le_refl (L x : EReal)) hyoung)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, f z = s := ⟨_, (EReal.coe_toReal hz (hbot z)).symm⟩
  rw [hs, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hbound
  rw [hr, hs, map_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

end MathlibExt.Analysis.Convex.EpsilonSubdifferential
