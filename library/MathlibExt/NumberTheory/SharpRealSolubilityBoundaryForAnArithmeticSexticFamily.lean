/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Real points on a two-parameter sextic family
-/
namespace SexticSolubility
private noncomputable def K : ℝ :=
  5 ^ 5 / 6 ^ 6

private noncomputable def F (a b x t : ℝ) : ℝ :=
  x ^ 6 + x ^ 5 + t ^ 5 * x + a * t ^ 6 + b

private noncomputable def Q (x y : ℝ) : ℝ :=
  1296 * x ^ 4 - 864 * x ^ 3 * y + 540 * x ^ 2 * y ^ 2 - 300 * x * y ^ 3 + 125 * y ^ 4

private lemma Qpos {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) : 0 < Q x y := by
  have e :
    11 * Q x y =
      11 * (36 * x ^ 2 - 12 * x * y) ^ 2 + (66 * x * y - 25 * y ^ 2) ^ 2 + 750 * y ^ 4 :=
    by unfold Q; ring
  by_cases hy : y = 0
  · subst y; have hx : x ≠ 0 := h.resolve_right (by simp)
    simp only [Q, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero,
      sub_zero, add_zero]
    positivity
  · have p : 0 < y ^ 4 := by positivity
    nlinarith [sq_nonneg (36 * x ^ 2 - 12 * x * y), sq_nonneg (66 * x * y - 25 * y ^ 2)]

private noncomputable def gap (x y : ℝ) : ℝ :=
  x ^ 6 + x ^ 5 * y + K * y ^ 6

private lemma gapFact (x y : ℝ) : 46656 * gap x y = (6 * x + 5 * y) ^ 2 * Q x y := by
  unfold gap K Q; ring

private lemma gapN (x y : ℝ) : 0 ≤ gap x y := by
  by_cases h : x ≠ 0 ∨ y ≠ 0
  · nlinarith only [gapFact x y, mul_nonneg (sq_nonneg (6 * x + 5 * y)) (Qpos h).le]
  · push Not at h; obtain ⟨rfl, rfl⟩ := h; norm_num [gap]

private lemma gapZ (x y : ℝ) : gap x y = 0 ↔ 6 * x + 5 * y = 0 := by
  have eq := gapFact x y; constructor
  · intro h; by_contra ne
    have nz : x ≠ 0 ∨ y ≠ 0 := by by_contra! z; obtain ⟨rfl, rfl⟩ := z; simp at ne
    have v : 0 < (6 * x + 5 * y) ^ 2 * Q x y := mul_pos (sq_pos_of_ne_zero ne) (Qpos nz)
    rw [h, mul_zero] at eq; linarith
  · intro h; rw [h] at eq; norm_num at eq; exact eq

private lemma scaling {a : ℝ} (ha : 0 < a) (z w : ℝ) :
    a * z ^ 6 + z ^ 5 * w + K * w ^ 6 / a ^ 5 = gap (a * z) w / a ^ 5 := by
  unfold gap
  field_simp

private noncomputable def c (a : ℝ) : ℝ :=
  1 - K / a ^ 5

private lemma valley {a : ℝ} (ha : 0 < a) (b x t : ℝ) :
    F a b x t = c a * x ^ 6 + x ^ 5 + b + gap (a * t) x / a ^ 5 := by
  have h := scaling ha t x; unfold c F; linear_combination h

private lemma above {a : ℝ} (h : K < a ^ 5) : 0 < a ∧ 0 < c a := by
  have k : 0 < K := by norm_num [K]
  have ha : 0 < a := by
    by_contra! z
    have p : a ^ 5 ≤ 0 := (by decide : Odd 5).pow_nonpos z; linarith
  exact ⟨ha, sub_pos.mpr ((div_lt_one₀ (pow_pos ha 5)).2 h)⟩

private noncomputable def x0 (a : ℝ) : ℝ :=
  -5 / (6 * c a)

private noncomputable def t0 (a : ℝ) : ℝ :=
  25 / (36 * a * c a)

private noncomputable def low (a b : ℝ) : ℝ :=
  b - K / (c a) ^ 5

private lemma splitGap {a : ℝ} (h : K < a ^ 5) (b x t : ℝ) :
    F a b x t = low a b + gap (c a * x) 1 / (c a) ^ 5 + gap (a * t) x / a ^ 5 := by
  obtain ⟨ha, hc⟩ := above h; rw [valley ha]; have v := scaling hc x 1; unfold low
  linear_combination v

private lemma sharp {a : ℝ} (h : K < a ^ 5) (b x t : ℝ) :
    low a b ≤ F a b x t ∧ (F a b x t = low a b ↔ x = x0 a ∧ t = t0 a) := by
  obtain ⟨ha, hc⟩ := above h; have e := splitGap h b x t
  have z := div_nonneg (gapN (c a * x) 1) (pow_pos hc 5).le
  have w := div_nonneg (gapN (a * t) x) (pow_pos ha 5).le
  constructor
  · linarith
  · constructor
    · intro hf
      have g : gap (c a * x) 1 = 0 :=
        (div_eq_zero_iff.mp
              (show gap (c a * x) 1 / (c a) ^ 5 = 0 by linarith)).resolve_right
          (pow_ne_zero _ hc.ne')
      have k : gap (a * t) x = 0 :=
        (div_eq_zero_iff.mp (show gap (a * t) x / a ^ 5 = 0 by linarith)).resolve_right
          (pow_ne_zero _ ha.ne')
      have gx := (gapZ ..).1 g; have gt := (gapZ ..).1 k; constructor
      · unfold x0; apply (eq_div_iff (by positivity)).2; linear_combination gx
      · unfold t0; apply (eq_div_iff (by positivity)).2
        linear_combination 6 * c a * gt - 5 * gx
    · rintro ⟨rfl, rfl⟩
      have gx : gap (c a * x0 a) 1 = 0 := (gapZ ..).2 (by unfold x0; field_simp; ring)
      have gt : gap (a * t0 a) (x0 a) = 0 :=
        (gapZ ..).2 (by unfold x0 t0; field_simp; ring)
      rw [gx, gt] at e; simpa using e

private lemma unbounded {a : ℝ} (ha : a ^ 5 ≤ K) (b M : ℝ) : ∃ x t : ℝ, F a b x t < M := by
  let s : ℝ := max 1 (b - M + 3); have hs : 1 ≤ s := le_max_left ..
  have large : b - M + 3 ≤ s := le_max_right ..
  have q : s ≤ s ^ 5 := by
    have k : 1 ≤ s ^ 4 := one_le_pow₀ hs
    nlinarith [mul_nonneg (show 0 ≤ s by linarith) (sub_nonneg.mpr k)]
  by_cases pos : 0 < a
  · let x : ℝ := -s; let t : ℝ := -5 * x / (6 * a); refine ⟨x, t, ?_⟩
    have z : gap (a * t) x = 0 := (gapZ ..).2 (by unfold t; field_simp; ring)
    rw [valley pos, z, zero_div, add_zero]
    have cc : c a ≤ 0 := sub_nonpos.mpr ((one_le_div₀ (pow_pos pos 5)).2 ha)
    have neg := mul_nonpos_of_nonpos_of_nonneg cc (by positivity : 0 ≤ x ^ 6)
    change c a * x ^ 6 + (-s) ^ 5 + b < M; rw [show (-s) ^ 5 = -s ^ 5 by ring]; linarith
  · refine ⟨1, -s, ?_⟩
    have neg :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt pos) (by positivity : 0 ≤ (-s) ^ 6)
    unfold F; norm_num; linarith

private lemma realPoint {a b : ℝ} :
    (∃ x t y : ℝ, y ^ 2 = -F a b x t) ↔ ¬(K < a ^ 5 ∧ 0 < low a b) := by
  constructor
  · rintro ⟨x, t, y, eq⟩ ⟨h, hp⟩; have u := (sharp h b x t).1; nlinarith [sq_nonneg y]
  · intro hn
    have w : ∃ x t : ℝ, F a b x t ≤ 0 := by
      by_cases h : K < a ^ 5
      · refine ⟨x0 a, t0 a, ?_⟩; rw [((sharp h b _ _).2).2 ⟨rfl, rfl⟩]
        exact le_of_not_gt (fun g => hn ⟨h, g⟩)
      · obtain ⟨x, t, v⟩ := unbounded (le_of_not_gt h) b 0; exact ⟨x, t, v.le⟩
    obtain ⟨x, t, g⟩ := w
    exact ⟨x, t, Real.sqrt (-F a b x t), Real.sq_sqrt (neg_nonneg.mpr g)⟩

/--
**The sharp real-solubility boundary for a sextic family.** For real $a,b$ consider the
affine equation
$$y^2=-F_{a,b}(x,t),\qquad F_{a,b}(x,t)=x^6+x^5+t^5x+at^6+b.$$
Put $\kappa=5^5/6^6$. If $a^5\le\kappa$, then $F_{a,b}$ has no finite lower bound on the
real plane. If $a^5>\kappa$, put $c=1-\kappa/a^5$. The global minimum is $b-\kappa/c^5$,
attained only at $x=-5/(6c)$, $t=25/(36ac)$.

Consequently the affine equation has no real point precisely when $a^5>\kappa$ and
$b>\kappa/c^5$, with $c$ defined in this region. For $a^5>\kappa$ and $b=\kappa/c^5$ there
is exactly one real point, with $y=0$. The original parameters $a=8$, $b=7$ lie strictly in
the region with no real points.

Source: Jean-Louis Colliot-Thélène and Bjorn Poonen, [Algebraic families of nonzero elements of Shafarevich-Tate groups](https://swc-math.github.io/aws/1999/99PoonenSha.pdf#page=4), §§2.2–2.3, pp. 3–4. The paper proves positivity for $(a,b)=(8,7)$ by weighted inequalities. The sharp boundary for variable $a,b$ and the equality point are derived here.
-/
public theorem sharp_real_solubility_boundary_for_an_arithmetic_sextic_family (a b : ℝ) :
    let κ : ℝ := 5 ^ 5 / 6 ^ 6
    let c := 1 - κ / a ^ 5
    let f (x t : ℝ) := x ^ 6 + x ^ 5 + t ^ 5 * x + a * t ^ 6 + b
    (a ^ 5 ≤ κ → ∀ m : ℝ, ∃ x t : ℝ, f x t < m) ∧
      (κ < a ^ 5 →
          ∀ x t : ℝ,
            b - κ / c ^ 5 ≤ f x t ∧
              (f x t = b - κ / c ^ 5 ↔ x = -5 / (6 * c) ∧ t = 25 / (36 * a * c))) ∧
        ((¬∃ x t y : ℝ, y ^ 2 = -f x t) ↔ κ < a ^ 5 ∧ b > κ / c ^ 5) ∧
          (κ < a ^ 5 →
              b = κ / c ^ 5 →
                ∀ x t y : ℝ,
                  y ^ 2 = -f x t ↔ x = -5 / (6 * c) ∧ t = 25 / (36 * a * c) ∧ y = 0) ∧
            (∀ x t : ℝ, 0 < x ^ 6 + x ^ 5 + t ^ 5 * x + 8 * t ^ 6 + 7) := by
  intro κ cc f
  refine ⟨fun ha m => unbounded ha b m, fun h x t => sharp h b x t, ?_, ?_, ?_⟩
  · change (¬∃ x t y : ℝ, y ^ 2 = -F a b x t) ↔ _; rw [realPoint, not_not]
    change (K < a ^ 5 ∧ 0 < b - K / (SexticSolubility.c a) ^ 5) ↔ _
    exact and_congr_right (fun _ => sub_pos)
  · intro h eq x t y; have hl : low a b = 0 := sub_eq_zero.mpr eq
    have u := sharp h b x t; constructor
    · intro v; have non := u.1; change y ^ 2 = -F a b x t at v
      have z : F a b x t = low a b := by nlinarith [sq_nonneg y]
      have xy := u.2.mp z; exact ⟨xy.1, xy.2, by nlinarith [sq_nonneg y]⟩
    · rintro ⟨rfl, rfl, rfl⟩; change (0 : ℝ) ^ 2 = -F a b (x0 a) (t0 a)
      rw [((sharp h b _ _).2).2 ⟨rfl, rfl⟩, hl]; norm_num
  · intro x t; have h : K < (8 : ℝ) ^ 5 := by norm_num [K]
    have p : 0 < low 8 7 := by norm_num [low, c, K]
    exact lt_of_lt_of_le p (sharp h 7 x t).1


end SexticSolubility
