/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Affine
public import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Endpoint constraints for Lipschitz curves

The two endpoint balls describe exactly which intermediate values a Lipschitz curve can take.
In a real inner product space these constraints also bound its deviation from its chord.
-/

public section

open Set AffineMap
open scoped NNReal

namespace LipschitzWith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma scaled_line_bound {a b : ℝ} (hab : a < b) {p q : V} {K : ℝ≥0}
    (h : dist p q ≤ K * (b - a)) :
    LipschitzWith K (fun x : ℝ => lineMap p q ((x - a) / (b - a))) := by
  refine lipschitzWith_iff_dist_le_mul.mpr (fun x y => ?_)
  rw [dist_lineMap_lineMap, Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right,
    abs_div, abs_of_pos (sub_pos.mpr hab), Real.dist_eq]
  calc
    _ ≤ |x - y| / (b - a) * (K * (b - a)) :=
      mul_le_mul_of_nonneg_left h (div_nonneg (abs_nonneg _) (sub_pos.mpr hab).le)
    _ = _ := by field_simp

/-- **Attainable intermediate values of a Lipschitz curve with fixed endpoints.** Let $a<t<b$,
let $K\ge0$, and fix vectors $p,q,w$ in a real normed space. There is a $K$-Lipschitz map
$f$ on the real line with $f(a)=p$, $f(t)=w$ and $f(b)=q$ if and only if
$\operatorname{dist}(p,w)\le K(t-a)$ and $\operatorname{dist}(w,q)\le K(b-t)$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf),
v6.3, §4.2, Exercise 4.2.3, p. 169, asks to prove that a differentiable real function with
bounded derivative is Lipschitz. The exact interpolation criterion is derived here. -/
theorem exists_curve_three_values_iff {a t b : ℝ} (hat : a < t) (htb : t < b)
    (K : ℝ≥0) (p w q : V) :
    (∃ f : ℝ → V, LipschitzWith K f ∧ f a = p ∧ f t = w ∧ f b = q) ↔
      dist p w ≤ K * (t - a) ∧ dist w q ≤ K * (b - t) := by
  constructor
  · rintro ⟨f, hf, rfl, rfl, rfl⟩
    constructor
    · simpa [Real.dist_eq, abs_sub_comm a t, abs_of_pos (sub_pos.mpr hat)] using hf.dist_le_mul a t
    · simpa [Real.dist_eq, abs_sub_comm t b, abs_of_pos (sub_pos.mpr htb)] using hf.dist_le_mul t b
  · rintro ⟨hp, hq⟩
    let L (x : ℝ) := lineMap p w ((x - a) / (t - a))
    let R (x : ℝ) := lineMap w q ((x - t) / (b - t))
    have hL : LipschitzWith K L := scaled_line_bound hat hp
    have hR : LipschitzWith K R := scaled_line_bound htb hq
    have hLt : L t = w := by simp [L, (sub_pos.mpr hat).ne']
    have hRt : R t = w := by simp [R]
    let f (x : ℝ) := if x ≤ t then L x else R x
    have hordered (x y : ℝ) (hxy : x ≤ y) : dist (f x) (f y) ≤ K * dist x y := by
      by_cases hy : y ≤ t
      · simpa only [f, ite_eq_left hy, ite_eq_left (hxy.trans hy)] using hL.dist_le_mul x y
      by_cases hx : x ≤ t
      · calc
          dist (f x) (f y) ≤ dist (f x) w + dist w (f y) := dist_triangle _ _ _
          _ ≤ K * dist x t + K * dist t y := by
            simpa only [f, ite_eq_left hx, ite_eq_right hy, hLt, hRt] using
              add_le_add (hL.dist_le_mul x t) (hR.dist_le_mul t y)
          _ = _ := by
            rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx),
              abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hy)),
              abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
      · simpa only [f, ite_eq_right hx, ite_eq_right hy] using hR.dist_le_mul x y
    refine ⟨f, lipschitzWith_iff_dist_le_mul.mpr (fun x y => ?_), ?_, ?_, ?_⟩
    · rcases le_total x y with h | h
      · exact hordered x y h
      · simpa only [dist_comm (f y) (f x), dist_comm y x] using hordered y x h
    · simp [f, L, hat.le]
    · simp [f, hLt]
    · simp [f, R, not_le.mpr htb, (sub_pos.mpr htb).ne']

end LipschitzWith

namespace LipschitzOnWith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma chord_identity (p w q : H) (s : ℝ) :
    dist w (lineMap p q s) ^ 2 = (1 - s) * dist w p ^ 2 + s * dist w q ^ 2 -
      s * (1 - s) * dist p q ^ 2 := by
  simp only [dist_eq_norm, lineMap_apply_module, ← real_inner_self_eq_norm_sq, inner_sub_left,
    inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_right, real_inner_comm]
  ring

/-- **Deviation of a Lipschitz curve from its chord.** Let $f:[a,b]\to H$ be $K$-Lipschitz,
where $H$ is a real inner product space, $a\le b$, and $K\ge0$. For $0\le s\le1$, set
$x=a+s(b-a)$ and $u=(1-s)f(a)+s f(b)$. Then
$\|f(x)-u\|^2\le s(1-s)\bigl(K^2(b-a)^2-\|f(b)-f(a)\|^2\bigr)$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf),
v6.3, §4.2, Exercise 4.2.3, p. 169, asks for Lipschitz continuity from a bounded derivative
on the real line. The estimate in terms of the endpoint distance is derived here. -/
theorem dist_sq_chord_le {f : ℝ → H} {a b : ℝ} {K : ℝ≥0} (hab : a ≤ b)
    (hf : LipschitzOnWith K f (Icc a b)) {s : ℝ} (hs : s ∈ Icc 0 1) :
    dist (f (a + s * (b - a))) (lineMap (f a) (f b) s) ^ 2 ≤
      s * (1 - s) * ((K * (b - a)) ^ 2 - dist (f a) (f b) ^ 2) := by
  let x := a + s * (b - a)
  have hd := sub_nonneg.mpr hab
  have hx : x ∈ Icc a b := by
    change a ≤ a + s * (b - a) ∧ a + s * (b - a) ≤ b
    constructor <;> nlinarith [mul_nonneg hs.1 hd, mul_nonneg (sub_nonneg.mpr hs.2) hd]
  have h₀ := hf.dist_le_mul x hx a (left_mem_Icc.mpr hab)
  have h₁ := hf.dist_le_mul x hx b (right_mem_Icc.mpr hab)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)] at h₀
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)] at h₁
  rw [chord_identity]
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h₀ 2) (sub_nonneg.mpr hs.2)
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h₁ 2) hs.1
  dsimp only [x] at *; linarith only [h₂, h₃]

end LipschitzOnWith
