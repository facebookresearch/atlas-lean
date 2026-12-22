/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Add
import MathlibExt.Analysis.ODE.StrictUpperLowerSolution

/-!
# Tests for strict upper and lower solutions

* For `u' = u² - t²`, the curve `t ↦ t` is a strict upper solution and `t ↦ -t` a strict lower
  solution on `[0, T)`.
* The derivative within `[t₀, T)` is the two-sided derivative inside the interval and the
  derivative from the right at `t₀`, so the definition asks for exactly these.
* A curve differentiable on `ℝ` whose derivative exceeds the field on `[t₀, T)` is a strict upper
  solution there.
* `b` is a strict upper solution of `f` exactly when `-b` is a strict lower solution of
  `(t, x) ↦ -f(t, -x)` on the reflected domain.
* A strict upper solution on `[t₀, T)` is one on every subinterval `[t₁, T₁)`.
* A constant `c` is a strict upper solution on an interval where `f(t, c) < 0`.
-/

namespace MathlibExtTest.Analysis.ODE.StrictUpperLowerSolution

open Set MathlibExt.Analysis.ODE

/-- For $u' = u^2 - t^2$, the curve $t \mapsto t$ is a strict upper solution on $[0, T)$. -/
example (T : ℝ) : IsStrictUpperSolution (fun t x ↦ x ^ 2 - t ^ 2) univ 0 T (fun t ↦ t) :=
  fun t _ ↦ ⟨mem_univ _, 1, (hasDerivAt_id' t).hasDerivWithinAt, by simp⟩

/-- For $u' = u^2 - t^2$, the curve $t \mapsto -t$ is a strict lower solution on $[0, T)$. -/
example (T : ℝ) : IsStrictLowerSolution (fun t x ↦ x ^ 2 - t ^ 2) univ 0 T (fun t ↦ -t) :=
  fun t _ ↦ ⟨mem_univ _, -1, (hasDerivAt_id' t).neg.hasDerivWithinAt, by simp⟩

/-- The derivative within $[t_0, T)$ is the two-sided derivative at every $t$ with
$t_0 < t < T$ and the derivative from the right at $t_0$, so a strict upper solution is exactly
a curve in $U$ with these derivatives above $f$. -/
example (f : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) (t₀ T : ℝ) (b : ℝ → ℝ) :
    IsStrictUpperSolution f U t₀ T b ↔
      ∀ t ∈ Ico t₀ T, (t, b t) ∈ U ∧
        (t₀ < t → ∃ d, HasDerivAt b d t ∧ f t (b t) < d) ∧
        (t = t₀ → ∃ d, HasDerivWithinAt b d (Ici t₀) t₀ ∧ f t₀ (b t₀) < d) := by
  constructor
  · intro h t ht
    obtain ⟨hU, d, hd, hfd⟩ := h t ht
    refine ⟨hU, fun h0 ↦ ⟨d, hd.hasDerivAt (Ico_mem_nhds h0 ht.2), hfd⟩, ?_⟩
    rintro rfl
    exact ⟨d, hd.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE ht.2), hfd⟩
  · intro h t ht
    obtain ⟨hU, hin, hend⟩ := h t ht
    refine ⟨hU, ?_⟩
    rcases ht.1.lt_or_eq with h0 | h0
    · obtain ⟨d, hd, hfd⟩ := hin h0
      exact ⟨d, hd.hasDerivWithinAt, hfd⟩
    · subst h0
      obtain ⟨d, hd, hfd⟩ := hend rfl
      exact ⟨d, hd.mono Ico_subset_Ici_self, hfd⟩

/-- A curve differentiable on $\mathbb{R}$ with $b'(t) > f(t, b(t))$ at every $t \in [t_0, T)$ is
a strict upper solution on $[t_0, T)$ of the field defined everywhere. -/
example (f : ℝ → ℝ → ℝ) (t₀ T : ℝ) (b : ℝ → ℝ) (hb : Differentiable ℝ b)
    (h : ∀ t ∈ Ico t₀ T, f t (b t) < deriv b t) : IsStrictUpperSolution f univ t₀ T b :=
  fun t ht ↦ ⟨mem_univ _, deriv b t, (hb t).hasDerivAt.hasDerivWithinAt, h t ht⟩

/-- A curve $b$ is a strict upper solution of $f$ exactly when $-b$ is a strict lower solution of
$(t, x) \mapsto -f(t, -x)$ on the reflected domain. -/
example (f : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) (t₀ T : ℝ) (b : ℝ → ℝ) :
    IsStrictUpperSolution f U t₀ T b ↔
      IsStrictLowerSolution (fun t x ↦ -f t (-x)) {p | (p.1, -p.2) ∈ U} t₀ T (fun t ↦ -b t) := by
  constructor
  · intro h t ht
    obtain ⟨hU, d, hd, hfd⟩ := h t ht
    exact ⟨by simpa using hU, -d, hd.neg, by simpa using hfd⟩
  · intro h t ht
    obtain ⟨hU, d, hd, hfd⟩ := h t ht
    refine ⟨by simpa using hU, -d, ?_, ?_⟩
    · convert hd.neg using 1
      funext x
      simp
    · simp only [neg_neg] at hfd
      linarith

/-- A strict upper solution on $[t_0, T)$ is a strict upper solution on every subinterval
$[t_1, T_1)$ with $t_0 \le t_1$ and $T_1 \le T$. -/
example (f : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) {t₀ t₁ T T₁ : ℝ} {b : ℝ → ℝ}
    (h : IsStrictUpperSolution f U t₀ T b) (h₀ : t₀ ≤ t₁) (h₁ : T₁ ≤ T) :
    IsStrictUpperSolution f U t₁ T₁ b := by
  intro t ht
  have hsub : Ico t₁ T₁ ⊆ Ico t₀ T := Ico_subset_Ico h₀ h₁
  obtain ⟨hU, d, hd, hfd⟩ := h t (hsub ht)
  exact ⟨hU, d, hd.mono hsub, hfd⟩

/-- A constant curve $c$ is a strict upper solution on $[t_0, T)$ when $f(t, c) < 0$ there. -/
example (f : ℝ → ℝ → ℝ) (t₀ T c : ℝ) (h : ∀ t ∈ Ico t₀ T, f t c < 0) :
    IsStrictUpperSolution f univ t₀ T (fun _ ↦ c) :=
  fun t ht ↦ ⟨mem_univ _, 0, hasDerivWithinAt_const _ _ _, h t ht⟩

end MathlibExtTest.Analysis.ODE.StrictUpperLowerSolution
