/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Consumer.DemandUniqueness
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Nash bargaining: strict quasi-concavity of the Nash product

For a convex set $S$ of utility pairs in the plane and a point $d$, the Nash product
$H(s) = (s_1 - d_1)(s_2 - d_2)$ is strictly quasi-concave on the pairs of $S$ that exceed $d$ in
both coordinates (`strictQuasiconcaveOn_nashProduct_of_convex`). This proves
`strictQuasiconcaveOn_nashProduct`, whose further hypotheses (the compactness of $S$,
$d \in S$ and a pair of $S$ above $d$) are not used.

## Implementation notes

The proof splits on whether $x - d$ and $y - d$ are ordered alike in both coordinates.
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory.NashBargainingSolution

/-- **The Nash product is strictly quasi-concave on a convex set where both players gain.**
Let $S$ be a convex subset of the plane $\mathbb{R}^2$, and write $s_1$ and $s_2$ for the
first and second coordinates of a point $s$ of the plane. Let $d = (d_1, d_2)$ be a point of the
plane, let $S_{>d} = \{s \in S : s_1 > d_1 \text{ and } s_2 > d_2\}$, and let
$H(s) = (s_1 - d_1)(s_2 - d_2)$ for every point $s$ of the plane. Then $H$ is strictly
quasi-concave on $S_{>d}$: the set $S_{>d}$ is convex, and $H(ax + by) > \min(H(x), H(y))$ for
all distinct $x, y \in S_{>d}$ and all real numbers $a, b > 0$ with $a + b = 1$. Neither
compactness of $S$, nor $d \in S$, nor a pair of $S$ above $d$ in both coordinates is needed.

Source: Derived here from the repository page [The Nash product is strictly quasi-concave where both players gain](https://github.com/facebookresearch/atlas-lean/blob/0400680878d0e6a9dc821c54d24b46cc51be8085/graph/roadmap/GameTheory/cooperative-games/nash-bargaining-solution/strict-quasi-concavity-of-the-nash-product.md). -/
public theorem strictQuasiconcaveOn_nashProduct_of_convex {S : Set (ℝ × ℝ)} (hconv : Convex ℝ S)
    (d : ℝ × ℝ) :
    MathlibExt.Economics.Consumer.StrictQuasiconcaveOn {s ∈ S | d.1 < s.1 ∧ d.2 < s.2}
      fun s : ℝ × ℝ ↦ (s.1 - d.1) * (s.2 - d.2) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    obtain ⟨hxS, hx1, hx2⟩ := hx
    obtain ⟨hyS, hy1, hy2⟩ := hy
    refine ⟨hconv hxS hyS ha hb hab, ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have hm : 0 < min (x.1 - d.1) (y.1 - d.1) := lt_min (sub_pos.mpr hx1) (sub_pos.mpr hy1)
      have h₁ := mul_le_mul_of_nonneg_left (min_le_left (x.1 - d.1) (y.1 - d.1)) ha
      have h₂ := mul_le_mul_of_nonneg_left (min_le_right (x.1 - d.1) (y.1 - d.1)) hb
      have h₃ : a * min (x.1 - d.1) (y.1 - d.1) + b * min (x.1 - d.1) (y.1 - d.1) =
          min (x.1 - d.1) (y.1 - d.1) := by rw [← add_mul, hab, one_mul]
      have h₄ : a * d.1 + b * d.1 = d.1 := by rw [← add_mul, hab, one_mul]
      nlinarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have hm : 0 < min (x.2 - d.2) (y.2 - d.2) := lt_min (sub_pos.mpr hx2) (sub_pos.mpr hy2)
      have h₁ := mul_le_mul_of_nonneg_left (min_le_left (x.2 - d.2) (y.2 - d.2)) ha
      have h₂ := mul_le_mul_of_nonneg_left (min_le_right (x.2 - d.2) (y.2 - d.2)) hb
      have h₃ : a * min (x.2 - d.2) (y.2 - d.2) + b * min (x.2 - d.2) (y.2 - d.2) =
          min (x.2 - d.2) (y.2 - d.2) := by rw [← add_mul, hab, one_mul]
      have h₄ : a * d.2 + b * d.2 = d.2 := by rw [← add_mul, hab, one_mul]
      nlinarith
  · intro x hx y hy hxy a b ha hb hab
    obtain ⟨-, hx1, hx2⟩ := hx
    obtain ⟨-, hy1, hy2⟩ := hy
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    -- Gains relative to the disagreement point.
    set u₁ := x.1 - d.1 with hu₁
    set u₂ := x.2 - d.2 with hu₂
    set v₁ := y.1 - d.1 with hv₁
    set v₂ := y.2 - d.2 with hv₂
    have hu₁0 : 0 < u₁ := sub_pos.mpr hx1
    have hu₂0 : 0 < u₂ := sub_pos.mpr hx2
    have hv₁0 : 0 < v₁ := sub_pos.mpr hy1
    have hv₂0 : 0 < v₂ := sub_pos.mpr hy2
    have e₁ : a * x.1 + b * y.1 - d.1 = a * u₁ + b * v₁ := by
      rw [hu₁, hv₁]; linear_combination d.1 * hab
    have e₂ : a * x.2 + b * y.2 - d.2 = a * u₂ + b * v₂ := by
      rw [hu₂, hv₂]; linear_combination d.2 * hab
    rw [e₁, e₂]
    -- The two points differ in some coordinate.
    have hne : u₁ ≠ v₁ ∨ u₂ ≠ v₂ := by
      by_contra h
      push Not at h
      exact hxy (Prod.ext (by linarith [h.1]) (by linarith [h.2]))
    rcases lt_or_ge ((u₁ - v₁) * (u₂ - v₂)) 0 with hneg | hnn
    · -- Opposite orders: the product at the mixture exceeds the weighted mean of the products.
      have key : (a * u₁ + b * v₁) * (a * u₂ + b * v₂) =
          a * (u₁ * u₂) + b * (v₁ * v₂) - a * b * ((u₁ - v₁) * (u₂ - v₂)) := by
        have hb' : b = 1 - a := by linarith
        subst hb'; ring
      rw [key]
      have hab0 : 0 < a * b := mul_pos ha hb
      have hD : 0 < a * b * -((u₁ - v₁) * (u₂ - v₂)) := mul_pos hab0 (neg_pos.mpr hneg)
      rcases le_total (u₁ * u₂) (v₁ * v₂) with h | h
      · rw [min_eq_left h]
        have hP : a * (u₁ * u₂) + b * (u₁ * u₂) = u₁ * u₂ := by rw [← add_mul, hab, one_mul]
        nlinarith [mul_nonneg hb.le (sub_nonneg.mpr h)]
      · rw [min_eq_right h]
        have hQ : a * (v₁ * v₂) + b * (v₁ * v₂) = v₁ * v₂ := by rw [← add_mul, hab, one_mul]
        nlinarith [mul_nonneg ha.le (sub_nonneg.mpr h)]
    · -- Same order: the mixture dominates the smaller point coordinatewise, strictly in one.
      have hcomp : (u₁ ≤ v₁ ∧ u₂ ≤ v₂) ∨ (v₁ ≤ u₁ ∧ v₂ ≤ u₂) := by
        rcases le_total u₁ v₁ with h1 | h1 <;> rcases le_total u₂ v₂ with h2 | h2
        · exact Or.inl ⟨h1, h2⟩
        · have h0 : (u₁ - v₁) * (u₂ - v₂) = 0 := le_antisymm (by nlinarith) hnn
          rcases mul_eq_zero.mp h0 with h | h
          · exact Or.inr ⟨by linarith, h2⟩
          · exact Or.inl ⟨h1, by linarith⟩
        · have h0 : (u₁ - v₁) * (u₂ - v₂) = 0 := le_antisymm (by nlinarith) hnn
          rcases mul_eq_zero.mp h0 with h | h
          · exact Or.inl ⟨by linarith, h2⟩
          · exact Or.inr ⟨h1, by linarith⟩
        · exact Or.inr ⟨h1, h2⟩
      have ha' : a = 1 - b := by linarith
      rcases hcomp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · -- `x` is below `y`: compare with the product at `x`.
        refine lt_of_le_of_lt (min_le_left _ _) ?_
        have hA : u₁ ≤ a * u₁ + b * v₁ := by rw [ha']; nlinarith
        have hB : u₂ ≤ a * u₂ + b * v₂ := by rw [ha']; nlinarith
        have hBpos : 0 < a * u₂ + b * v₂ := by positivity
        rcases hne with h | h
        · have hA' : u₁ < a * u₁ + b * v₁ := by
            rw [ha']; nlinarith [lt_of_le_of_ne h1 h]
          linarith [mul_lt_mul_of_pos_right hA' hBpos, mul_le_mul_of_nonneg_left hB hu₁0.le]
        · have hB' : u₂ < a * u₂ + b * v₂ := by
            rw [ha']; nlinarith [lt_of_le_of_ne h2 h]
          linarith [mul_le_mul_of_nonneg_right hA hBpos.le, mul_lt_mul_of_pos_left hB' hu₁0]
      · -- `y` is below `x`: compare with the product at `y`.
        refine lt_of_le_of_lt (min_le_right _ _) ?_
        have hb' : b = 1 - a := by linarith
        have hA : v₁ ≤ a * u₁ + b * v₁ := by rw [hb']; nlinarith
        have hB : v₂ ≤ a * u₂ + b * v₂ := by rw [hb']; nlinarith
        have hBpos : 0 < a * u₂ + b * v₂ := by positivity
        rcases hne with h | h
        · have hA' : v₁ < a * u₁ + b * v₁ := by
            rw [hb']; nlinarith [lt_of_le_of_ne h1 (Ne.symm h)]
          linarith [mul_lt_mul_of_pos_right hA' hBpos, mul_le_mul_of_nonneg_left hB hv₁0.le]
        · have hB' : v₂ < a * u₂ + b * v₂ := by
            rw [hb']; nlinarith [lt_of_le_of_ne h2 (Ne.symm h)]
          linarith [mul_le_mul_of_nonneg_right hA hBpos.le, mul_lt_mul_of_pos_left hB' hv₁0]

-- Derived from `strictQuasiconcaveOn_nashProduct_of_convex`, which needs neither compactness, nor
-- `d ∈ S`, nor a pair of `S` above `d`.
set_option linter.unusedVariables false in
/-- **The Nash product is strictly quasi-concave where both players gain.** Let $S$ be a compact
convex subset of the plane $\mathbb{R}^2$, and write $s_1$ and $s_2$ for the first and second
coordinates of a point $s$ of the plane. Let $d = (d_1, d_2)$ be a point of $S$, and assume that
some $s \in S$ satisfies $s_1 > d_1$ and $s_2 > d_2$. Let
$S_{>d} = \{s \in S : s_1 > d_1 \text{ and } s_2 > d_2\}$, and let
$H(s) = (s_1 - d_1)(s_2 - d_2)$ for every point $s$ of the plane. Then $H$ is strictly
quasi-concave on $S_{>d}$: the set $S_{>d}$ is convex, and $H(ax + by) > \min(H(x), H(y))$ for
all distinct $x, y \in S_{>d}$ and all real numbers $a, b > 0$ with $a + b = 1$.

Source: [M. J. Osborne and A. Rubinstein, *Bargaining and Markets* (authors' reprint of
23 February 2005: Definition 2.1, §2.1, p. 10, and proof of Theorem 2.2, part (a), §2.3, p. 13;
PDF pages 22 and 25)][osborne2005bargaining]. The hypotheses are those of Definition 2.1,
and part (a) states that $H$ is strictly quasi-concave on $S_{>d}$. The source does not define
strict quasi-concavity, and it does not prove that $S_{>d}$ is convex. -/
@[nolint unusedArguments]
public theorem strictQuasiconcaveOn_nashProduct {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hconv : Convex ℝ S) {d : ℝ × ℝ} (hd : d ∈ S) (hstrict : ∃ s ∈ S, d.1 < s.1 ∧ d.2 < s.2) :
    MathlibExt.Economics.Consumer.StrictQuasiconcaveOn {s ∈ S | d.1 < s.1 ∧ d.2 < s.2}
      fun s : ℝ × ℝ ↦ (s.1 - d.1) * (s.2 - d.2) :=
  strictQuasiconcaveOn_nashProduct_of_convex hconv d

end MathlibExt.GameTheory.NashBargainingSolution
