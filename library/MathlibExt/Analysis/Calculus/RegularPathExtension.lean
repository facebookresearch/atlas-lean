/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc

/-!
# Extending a regular path past its endpoints

Clamp the velocity to its endpoint values, not the path to its endpoint positions. Integrating
that continuous velocity yields a global extension with affine tails; a nonzero velocity stays
nonzero at the two joins and everywhere beyond them.
-/

@[expose] public section

open Set MeasureTheory
open scoped Interval

namespace RegularPathExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ}

/-- **Tangent extension by integration of the clamped velocity.**
For a path $\gamma$ with values in a real Banach space and $a\le b$, start at $\gamma(a)$ and
integrate from $a$ to $t$ the interval derivative evaluated at the nearest point of $[a,b]$.

Source: The regular path extension problem is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.2, Exercise 9.2.9, p. 81, with the
smooth path convention of Definition 9.2.1, p. 71. This integral construction is derived here. -/
noncomputable def tangentExtension (hab : a ≤ b) (γ : ℝ → E) (t : ℝ) : E :=
  γ a + ∫ u in a..t, derivWithin γ (Icc a b) (projIcc a b hab u)

/-- **A global continuously differentiable extension with affine endpoint rays.**
Let $\gamma$ be $C^1$ on $[a,b]$, $a<b$, in a real Banach space. The tangent extension equals
$\gamma$ there and is $C^1$ on the whole line. Its derivative at each time is the original
interval derivative at the nearest point of $[a,b]$. On either exterior ray the extension is
affine, following the corresponding endpoint tangent with its original velocity.

Source: The Euclidean regular extension problem is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.2, Exercise 9.2.9, p. 81. The
Banach-space statement without regularity, the global domain, clamped derivative and affine
endpoint formulas are derived here. -/
theorem tangentExtension_spec (hab : a < b) {γ : ℝ → E} (hγ : ContDiffOn ℝ 1 γ (Icc a b)) :
    let G := tangentExtension hab.le γ
    let v := derivWithin γ (Icc a b)
    EqOn G γ (Icc a b) ∧ ContDiff ℝ 1 G ∧ (∀ t, HasDerivAt G (v (projIcc a b hab.le t)) t) ∧
      (∀ t ≤ a, G t = γ a + (t - a) • v a) ∧ ∀ t ≥ b, G t = γ b + (t - b) • v b := by
  let v := derivWithin γ (Icc a b)
  let w (t : ℝ) := v (projIcc a b hab.le t)
  have hw : Continuous w :=
    (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)).domRestrict.comp
      continuous_projIcc
  let G := tangentExtension hab.le γ
  have hG (t) : HasDerivAt G (w t) t := (intervalIntegral.integral_hasDerivAt_right
    (hw.intervalIntegrable a t) (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt).const_add (γ a)
  have hag : EqOn G γ (Icc a b) := by
    intro t ht
    change γ a + (∫ u in a..t, w u) = γ t
    have heq : ∫ u in a..t, w u = γ t - γ a := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hγ.continuousOn.mono (Icc_subset_Icc_right ht.2)) _ (hw.intervalIntegrable _ _)
      intro x hx
      have hxb := hx.2.trans_le ht.2
      have hxI : x ∈ Icc a b := ⟨hx.1.le, hxb.le⟩
      have hd := ((hγ.differentiableOn one_ne_zero) x hxI).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hx.1 hxb)
      simpa only [w, projIcc_of_mem hab.le hxI] using hd
    rw [heq]; abel
  refine ⟨hag, contDiff_one_iff_deriv.mpr ⟨fun t => (hG t).differentiableAt, ?_⟩, hG, ?_, ?_⟩
  · exact hw.congr fun t => (hG t).deriv.symm
  · intro t ht
    change γ a + (∫ u in a..t, w u) = _
    have heq : EqOn w (fun _ => v a) [[a,t]] := by
      rw [uIcc_of_ge ht]; intro x hx; simp only [w, projIcc_of_le_left hab.le hx.2]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const]
  · intro t ht
    have heq : EqOn w (fun _ => v b) [[b,t]] := by
      rw [uIcc_of_le ht]; intro x hx; simp only [w, projIcc_of_right_le hab.le hx.1]
    have hb := hag (right_mem_Icc.mpr hab.le)
    change γ a + (∫ u in a..b, w u) = γ b at hb
    change γ a + (∫ u in a..t, w u) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable a b)
      (hw.intervalIntegrable b t), ← add_assoc, hb, intervalIntegral.integral_congr heq,
      intervalIntegral.integral_const]

/-- **Extension of a regular path beyond both endpoints.**
Let $a<b$ and let $\gamma:[a,b]\to\mathbb R^n$ be $C^1$ with nonzero interval derivative
everywhere, including both endpoints. For some $\varepsilon>0$ it extends to a $C^1$ path on
$(a-\varepsilon,b+\varepsilon)$ with nonzero velocity throughout that open interval.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.2, Exercise 9.2.9, p. 81, using Definition 9.2.1, p. 71. -/
theorem exists_regular_extension {n : ℕ} (hab : a < b) {γ : ℝ → Fin n → ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Icc a b)) (hreg : ∀ t ∈ Icc a b, derivWithin γ (Icc a b) t ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ G : ℝ → Fin n → ℝ, EqOn G γ (Icc a b) ∧
      ContDiffOn ℝ 1 G (Ioo (a - ε) (b + ε)) ∧ ∀ t ∈ Ioo (a - ε) (b + ε), deriv G t ≠ 0 := by
  obtain ⟨heq, hC, hd, -, -⟩ := tangentExtension_spec hab hγ
  refine ⟨1, zero_lt_one, _, heq, hC.contDiffOn, fun t _ => ?_⟩
  rw [(hd t).deriv]
  exact hreg _ (projIcc a b hab.le t).property

end RegularPathExtension
