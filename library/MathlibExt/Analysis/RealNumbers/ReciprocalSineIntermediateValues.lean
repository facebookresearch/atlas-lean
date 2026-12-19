/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The intermediate value property of the sine of the reciprocal

On either side of zero, every interval ending at zero contains a preimage of every
level from $-1$ to $1$, including the extreme levels. This determines which values at
zero preserve the intermediate value property, even though no choice gives continuity.
-/

public section

open Set

namespace Real

private lemma exists_sin_inv_eq_near_right {d y : ℝ} (hd : 0 < d) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ∃ x ∈ Ioo 0 d, sin x⁻¹ = y := by
  obtain ⟨θ, _, hθ⟩ := surjOn_sin hy
  have hp : 0 < 2 * π := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((d⁻¹ - θ) / (2 * π))
  have h := (div_lt_iff₀ hp).mp hn
  have hθ' : d⁻¹ < θ + n * (2 * π) := by linarith
  have hpos := (inv_pos.mpr hd).trans hθ'
  exact ⟨(θ + n * (2 * π))⁻¹, ⟨inv_pos.mpr hpos, (inv_lt_comm₀ hpos hd).mpr hθ'⟩, by
    rw [inv_inv, sin_add_nat_mul_two_pi, hθ]⟩

/-- **One-sided ranges of the sine of the reciprocal at zero.**
For each $d>0$, the image of $(0,d)$ under $x\mapsto\sin(1/x)$ is $[-1,1]$, and the
image of $(-d,0)$ under the same function is also $[-1,1]$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.3, Exercise 3.3.4, p. 136, https://www.jirka.org/ra/. The exercise asks for intermediate
values; the two full one-sided image formulas are derived here. -/
theorem image_sin_inv_on_each_side_of_zero {d : ℝ} (hd : 0 < d) :
    (fun x : ℝ ↦ sin x⁻¹) '' Ioo 0 d = Icc (-1) 1 ∧
    (fun x : ℝ ↦ sin x⁻¹) '' Ioo (-d) 0 = Icc (-1) 1 := by
  have sub (s : Set ℝ) : (fun x : ℝ ↦ sin x⁻¹) '' s ⊆ Icc (-1) 1 := by
    rintro _ ⟨x, _, rfl⟩; exact sin_mem_Icc _
  refine ⟨Subset.antisymm (sub _) (fun _ hy ↦ exists_sin_inv_eq_near_right hd hy),
    Subset.antisymm (sub _) ?_⟩
  intro y hy
  have hneg : -y ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith [hy.1, hy.2]
  obtain ⟨x, hx, hxy⟩ := exists_sin_inv_eq_near_right hd hneg
  exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by simp [hxy]⟩

/-- **Values at zero preserving the intermediate value property of the reciprocal sine.**
Let $f:\mathbb R\to\mathbb R$ agree with $x\mapsto\sin(1/x)$ for $x\ne0$. Then
$f(0)\in[-1,1]$ if and only if the following holds: for every $a<b$, every $y$ strictly
between $f(a)$ and $f(b)$ in either order is attained by $f$ at some point of $(a,b)$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.3, Exercise 3.3.4, p. 136, https://www.jirka.org/ra/. The exercise prescribes zero at the
origin; the criterion for an arbitrary assigned value there is derived here. -/
theorem intermediate_values_sin_inv_iff_value_at_zero {f : ℝ → ℝ}
    (h : ∀ x ≠ 0, f x = sin x⁻¹) :
    (∀ a b : ℝ, a < b → Ioo (f a) (f b) ∪ Ioo (f b) (f a) ⊆ f '' Ioo a b) ↔
      f 0 ∈ Icc (-1) 1 := by
  constructor
  · intro hp
    constructor
    · by_contra! hbad
      obtain ⟨y, hy, hy'⟩ := exists_between hbad
      have h1 : -1 ≤ f 1 := by rw [h 1 one_ne_zero]; exact neg_one_le_sin _
      obtain ⟨x, hx, e⟩ := hp 0 1 zero_lt_one (Or.inl ⟨hy, hy'.trans_le h1⟩)
      rw [← e, h _ hx.1.ne'] at hy'
      exact (neg_one_le_sin _).not_gt hy'
    · by_contra! hbad
      obtain ⟨y, hy, hy'⟩ := exists_between hbad
      have h1 : f 1 ≤ 1 := by rw [h 1 one_ne_zero]; exact sin_le_one _
      obtain ⟨x, hx, e⟩ := hp 0 1 zero_lt_one (Or.inr ⟨h1.trans_lt hy, hy'⟩)
      rw [← e, h _ hx.1.ne'] at hy
      exact (sin_le_one _).not_gt hy
  · intro hz a b hab
    have hm (x : ℝ) : f x ∈ Icc (-1) 1 := by
      by_cases he : x = 0
      · exact he ▸ hz
      · rw [h x he]; exact sin_mem_Icc _
    by_cases ho : (0 : ℝ) ∈ Icc a b
    · intro y hy
      have hy' : y ∈ Icc (-1 : ℝ) 1 := by
        rcases hy with hy | hy
        · exact ⟨(hm a).1.trans hy.1.le, hy.2.le.trans (hm b).2⟩
        · exact ⟨(hm b).1.trans hy.1.le, hy.2.le.trans (hm a).2⟩
      rcases lt_or_ge 0 b with hpos | hnon
      · obtain ⟨x, hx, hxy⟩ := exists_sin_inv_eq_near_right hpos hy'
        exact ⟨x, ⟨ho.1.trans_lt hx.1, hx.2⟩, (h x hx.1.ne').trans hxy⟩
      · have hb : b = 0 := ho.2.antisymm' hnon
        subst b
        have hh := (image_sin_inv_on_each_side_of_zero (neg_pos.mpr hab)).2
        rw [neg_neg] at hh
        obtain ⟨x, hx, hxy⟩ := (hh ▸ hy' : y ∈ (fun x : ℝ ↦ sin x⁻¹) '' Ioo a 0)
        exact ⟨x, hx, (h x hx.2.ne).trans hxy⟩
    · have hc : ContinuousOn (fun x : ℝ ↦ sin x⁻¹) (Icc a b) := by
        apply continuous_sin.comp_continuousOn
        exact continuousOn_id.inv₀ (fun x hx he ↦ ho (he ▸ hx))
      have hfc : ContinuousOn f (Icc a b) := hc.congr fun x hx ↦ h x (fun he ↦ ho (he ▸ hx))
      exact union_subset (intermediate_value_Ioo hab.le hfc) (intermediate_value_Ioo' hab.le hfc)

/-- **Intermediate values of the reciprocal sine filled by zero.**
Set $f(x)=\sin(1/x)$ for $x\ne0$ and $f(0)=0$. If $a<b$ and $y$ lies strictly between
$f(a)$ and $f(b)$ in either order, there exists $x\in(a,b)$ with $f(x)=y$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.3, Exercise 3.3.4, p. 136, https://www.jirka.org/ra/. -/
theorem exists_sin_inv_eq_of_strictly_between (a b : ℝ) (hab : a < b) {y : ℝ}
    (hy : sin a⁻¹ < y ∧ y < sin b⁻¹ ∨ sin b⁻¹ < y ∧ y < sin a⁻¹) :
    ∃ x ∈ Ioo a b, sin x⁻¹ = y :=
  (intermediate_values_sin_inv_iff_value_at_zero (f := fun x : ℝ ↦ sin x⁻¹) (fun _ _ ↦ rfl)).mpr
    (by simp [mem_Icc]) a b hab hy

end Real
