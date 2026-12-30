/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MoserWormCover
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The Norwood–Poole cover for unit arcs

This module states and proves two claims about Moser's worm problem without convexity:

* `nonconvexCoverNorwoodPoole2003`, that some universal cover of the unit arcs has area at most
  `0.260437`, proved as `nonconvexCoverNorwoodPoole2003_holds`;
* `nonconvexUpperBoundNorwoodPoole2003`, that the nonconvex worm cover constant is at most
  `0.260437`, proved as `nonconvexUpperBoundNorwoodPoole2003_holds`.

The proof uses a region studied by Norwood and Poole: the points `(x, y)` with `|x| ≤ 1 / 2` and
`√(2 * w * |x| + w ^ 2) ≤ y - c ≤ √(r ^ 2 - x ^ 2)`, where `c = -231 / 320`, `r = 281 / 320` and
`w = 121 / 320`. Every point of its upper boundary is at distance `r` from `(0, c)`, and every point
`(x, y)` of its lower boundary at distance `|x| + w`. Its highest point is `(0, 5 / 32)`. In the
private lemmas all lengths are multiplied by `320`, so that each half of a unit arc has length
`160`.

## References

* [R. Norwood and G. Poole, *An Improved Upper Bound for Leo Moser's Worm Problem* (§3,
  pp. 411–412, and §4, Theorem, p. 413)][norwood2003improved]. Section 3 defines these regions, with
  any height between `0` and `1 / 4` instead of `5 / 32`. The Theorem of Section 4 states the value
  `0.260437` for the region of height about `0.1527985`, enlarged near its two ends. The proof here
  is different and uses the height `5 / 32` without enlargement.
-/

@[expose] public section

open MeasureTheory Set

namespace MoserConvexWormCoverConstant

/-- **The Norwood–Poole cover claim.** Call a nonempty set $\Omega \subseteq \mathbb{C}$ a
universal cover if every continuous curve $\gamma : [0, 1] \to \mathbb{C}$ of length exactly $1$
can be moved into $\Omega$ by some rotation followed by a translation. This is the proposition
that some universal cover has area (Lebesgue outer measure) at most $0.260437$.

Source: Optimization Problems, constant 13a (frozen 2c1968cd); source-specific interval-arc
adaptation.
-/
def nonconvexCoverNorwoodPoole2003 : Prop :=
  ∃ Ω : Set ℂ, IsUniversalCover Ω ∧ volume Ω ≤ ENNReal.ofReal ((2604370 : ℝ) / 10000000)

/-- **Statement of the Norwood–Poole upper bound $0.260437$ for worm covers.** The proposition
that the nonconvex worm cover constant, the infimum of the areas (Lebesgue outer measures) of
planar sets containing a rotated and translated copy of every planar curve of length $1$, is at
most $0.260437$.

Source: Optimization Problems, constant 13a (frozen 2c1968cd); source-specific interval-arc
adaptation.
-/
def nonconvexUpperBoundNorwoodPoole2003 : Prop :=
  nonconvexWormCoverConstant ≤ (2604370 : ℝ) / 10000000

/-- **Choosing an angle.** Let `h₁ h₂ k₁ k₂` be continuous functions of period `p + p` such that,
for `i = 1, 2` and every `x`, `hᵢ x ≤ ε` implies `hᵢ x ≤ kᵢ x`, and `hᵢ x < ε` or `hᵢ (x + p) < ε`.
Suppose also that the conclusion holds as soon as some `x` satisfies `h₁ x ≤ ε` and `k₁ < h₂ ≤ ε` at
both `x` and `x + p`, or the same with the indices exchanged. Then
`max (h₁ y) (h₂ y) ≤ min (k₁ y) (k₂ y)` for some `y`. -/
private theorem exists_max_le_min {h₁ h₂ k₁ k₂ : ℝ → ℝ} {p ε : ℝ}
    (ch₁ : Continuous h₁) (ch₂ : Continuous h₂) (ck₁ : Continuous k₁) (ck₂ : Continuous k₂)
    (per₁ : ∀ x, h₁ (x + p + p) = h₁ x) (per₂ : ∀ x, h₂ (x + p + p) = h₂ x)
    (perk₁ : ∀ x, k₁ (x + p + p) = k₁ x) (perk₂ : ∀ x, k₂ (x + p + p) = k₂ x)
    (hk₁ : ∀ x, h₁ x ≤ ε → h₁ x ≤ k₁ x) (hk₂ : ∀ x, h₂ x ≤ ε → h₂ x ≤ k₂ x)
    (hh₁ : ∀ x, h₁ x < ε ∨ h₁ (x + p) < ε) (hh₂ : ∀ x, h₂ x < ε ∨ h₂ (x + p) < ε)
    (X₁ : ∀ x, h₁ x ≤ ε → k₁ x < h₂ x → h₂ x ≤ ε → k₁ (x + p) < h₂ (x + p) → h₂ (x + p) ≤ ε →
      ∃ y, max (h₁ y) (h₂ y) ≤ min (k₁ y) (k₂ y))
    (X₂ : ∀ x, h₂ x ≤ ε → k₂ x < h₁ x → h₁ x ≤ ε → k₂ (x + p) < h₁ (x + p) → h₁ (x + p) ≤ ε →
      ∃ y, max (h₁ y) (h₂ y) ≤ min (k₁ y) (k₂ y)) :
    ∃ y, max (h₁ y) (h₂ y) ≤ min (k₁ y) (k₂ y) := by
  by_contra hno
  have X₁' (x) (a : h₁ x ≤ ε) (b : k₁ x < h₂ x) (c : h₂ x ≤ ε) (d : k₁ (x + p) < h₂ (x + p)) :
      ε < h₂ (x + p) := not_le.mp fun e => hno (X₁ x a b c d e)
  have X₂' (x) (a : h₂ x ≤ ε) (b : k₂ x < h₁ x) (c : h₁ x ≤ ε) (d : k₂ (x + p) < h₁ (x + p)) :
      ε < h₁ (x + p) := not_le.mp fun e => hno (X₂ x a b c d e)
  -- where both `hᵢ` are at most `ε`, one of them exceeds the `kⱼ` of the other index
  have key (x) (h1 : h₁ x ≤ ε) (h2 : h₂ x ≤ ε) : k₁ x < h₂ x ∨ k₂ x < h₁ x := by
    by_contra! d
    exact hno ⟨x, max_le (le_min (hk₁ x h1) d.2) (le_min d.1 (hk₂ x h2))⟩
  let P : Set ℝ := {x | (h₁ x ≤ ε ∧ h₂ x ≤ ε) ∧ h₁ x ≤ k₂ x} ∪
    {x | (h₁ (x + p) ≤ ε ∧ h₂ (x + p) ≤ ε) ∧ h₂ (x + p) ≤ k₁ (x + p)} ∪
    {x | ε ≤ h₂ x ∧ ε ≤ h₁ (x + p)}
  let Q : Set ℝ := {x | (h₁ x ≤ ε ∧ h₂ x ≤ ε) ∧ h₂ x ≤ k₁ x} ∪
    {x | (h₁ (x + p) ≤ ε ∧ h₂ (x + p) ≤ ε) ∧ h₁ (x + p) ≤ k₂ (x + p)} ∪
    {x | ε ≤ h₁ x ∧ ε ≤ h₂ (x + p)}
  have cs : Continuous fun x : ℝ => x + p := by fun_prop
  have cl {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) : IsClosed {x | f x ≤ g x} :=
    isClosed_le hf hg
  have ce : Continuous fun _ : ℝ => ε := continuous_const
  have cP : IsClosed P :=
    ((((cl ch₁ ce).inter (cl ch₂ ce)).inter (cl ch₁ ck₂)).union
      (((cl (ch₁.comp cs) ce).inter (cl (ch₂.comp cs) ce)).inter
        (cl (ch₂.comp cs) (ck₁.comp cs)))).union ((cl ce ch₂).inter (cl ce (ch₁.comp cs)))
  have cQ : IsClosed Q :=
    ((((cl ch₁ ce).inter (cl ch₂ ce)).inter (cl ch₂ ck₁)).union
      (((cl (ch₁.comp cs) ce).inter (cl (ch₂.comp cs) ce)).inter
        (cl (ch₁.comp cs) (ck₂.comp cs)))).union ((cl ce ch₁).inter (cl ce (ch₂.comp cs)))
  have hPQ (x) :
      (x ∈ P ∨ x ∈ Q) ∧ ¬(x ∈ P ∧ x ∈ Q) ∧ (x ∈ P → x + p ∈ Q) ∧ (x ∈ Q → x + p ∈ P) := by
    have a₁ := X₁' x
    have a₂ := X₂' x
    have b₁ := key x
    have b₂ := key (x + p)
    have c₁ := hk₁ x
    have c₂ := hk₂ x
    have c₃ := hk₁ (x + p)
    have c₄ := hk₂ (x + p)
    have d₁ := hh₁ x
    have d₂ := hh₂ x
    simp only [P, Q, mem_union, mem_ofPred_eq, per₁, per₂, perk₁, perk₂]
    clear X₁ X₂ X₁' X₂' key hk₁ hk₂ hh₁ hh₂ hno
    refine ⟨?_, ?_, ?_, ?_⟩
    · grind
    · grind
    · rintro ((h | h) | h)
      exacts [.inl (.inr h), .inl (.inl h), .inr h.symm]
    · rintro ((h | h) | h)
      exacts [.inl (.inr h), .inl (.inl h), .inr h.symm]
  have hne : P.Nonempty ∧ Q.Nonempty := by
    rcases (hPQ 0).1 with h | h
    · exact ⟨⟨_, h⟩, ⟨_, (hPQ 0).2.2.1 h⟩⟩
    · exact ⟨⟨_, (hPQ 0).2.2.2 h⟩, ⟨_, h⟩⟩
  obtain ⟨x, -, hx⟩ := isPreconnected_closed_iff.mp (isPreconnected_univ (α := ℝ)) P Q cP cQ
    (fun x _ => (hPQ x).1) (by simpa using hne.1) (by simpa using hne.2)
  exact (hPQ x).2.1 hx

/-! ### Lifts of a point -/

/-- The least `e` such that `z + e * I` is on or above the lower curve of the cover, all lengths
being multiplied by `320`. -/
private noncomputable def minLift (z : ℂ) : ℝ := √(242 * |z.re| + 14641) - 231 - z.im
/-- The greatest `e` such that `z + e * I` is on or below the circle that bounds the cover from
above, for `|z.re| ≤ 281`, all lengths being multiplied by `320`. -/
private noncomputable def maxLift (z : ℂ) : ℝ := √(78961 - z.re ^ 2) - 231 - z.im

/-! ### Legs -/

/-- A *leg* is a continuous path through `0` such that the polygon from `0` through any three
successive points of the path has length at most `160`. -/
private structure Leg (σ : ArcParameter → ℂ) : Prop where
  continuous : Continuous σ
  exists_eq_zero : ∃ t, σ t = 0
  length_le : ∀ a b c, a ≤ b → b ≤ c → ‖σ a‖ + ‖σ b - σ a‖ + ‖σ c - σ b‖ ≤ 160

variable {σ : ArcParameter → ℂ}

/-- The polygon from `0` through two successive points of a leg has length at most `160`. -/
private theorem Leg.length_two_le (h : Leg σ) {a b} (hab : a ≤ b) :
    ‖σ a‖ + ‖σ b - σ a‖ ≤ 160 := by
  have := h.length_le a b b hab le_rfl
  simpa using this

/-- The points of a leg have norm at most `160`. -/
private theorem Leg.norm_le (h : Leg σ) (a) : ‖σ a‖ ≤ 160 := by
  have := h.length_le a a a le_rfl le_rfl
  simpa using this

private theorem sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- The square of the distance from `z` to the point `-r * I` of the `y`-axis. -/
private theorem sq_norm_add_mul_I (z : ℂ) (r : ℝ) :
    ‖z + r * Complex.I‖ ^ 2 = z.re ^ 2 + (z.im + r) ^ 2 := by
  rw [sq_norm_eq]; simp

/-- A complex number `x + y * I` with `x ^ 2 + y ^ 2 ≤ r ^ 2` and `0 ≤ r` has norm at most `r`. -/
private theorem norm_le_of_sq_le {z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : z.re ^ 2 + z.im ^ 2 ≤ r ^ 2) : ‖z‖ ≤ r :=
  (sq_le_sq₀ (norm_nonneg z) hr).mp (by rwa [sq_norm_eq])

/-- The Cauchy–Schwarz inequality `a * p + b * q ≤ c * ‖z‖`, where `(a, b)` has norm at most `c` and
`(p, q)` has norm at most `‖z‖`. -/
private theorem linear_le_mul_norm {a b c p q : ℝ} (hc : 0 ≤ c) (h : a ^ 2 + b ^ 2 ≤ c ^ 2) {z : ℂ}
    (hz : p ^ 2 + q ^ 2 ≤ z.re ^ 2 + z.im ^ 2) : a * p + b * q ≤ c * ‖z‖ := by
  have h1 : (a * p + b * q) ^ 2 ≤ (c * ‖z‖) ^ 2 := by
    rw [mul_pow, sq_norm_eq]
    calc _ ≤ (a ^ 2 + b ^ 2) * (p ^ 2 + q ^ 2) := by nlinarith [sq_nonneg (a * q - b * p)]
      _ ≤ _ := mul_le_mul h hz (by positivity) (by positivity)
  exact (abs_le_of_sq_le_sq' h1 (by positivity)).2

/-- The height above the centre `(0, -231)` of a point lifted by its least lift. -/
private theorem add_minLift (z : ℂ) : z.im + minLift z + 231 = √(242 * |z.re| + 14641) := by
  rw [minLift]; ring

/-- Lifted by its least lift, a point satisfies the squared equation of the lower curve. -/
private theorem minLift_sq (z : ℂ) : (z.im + minLift z + 231) ^ 2 = 242 * |z.re| + 14641 := by
  rw [add_minLift, Real.sq_sqrt (by positivity)]

/-- Lifted by its least lift, a point is at least `121` higher than the centre `(0, -231)`. -/
private theorem le_add_minLift (z : ℂ) : 121 ≤ z.im + minLift z + 231 := by
  rw [add_minLift]
  apply Real.le_sqrt_of_sq_le
  linarith [abs_nonneg z.re]

/-- A lift that puts `z` on or above the lower curve is at least the least lift of `z`. -/
private theorem minLift_le {z : ℂ} {e : ℝ} (h0 : 0 ≤ z.im + e + 231)
    (h : 242 * |z.re| + 14641 ≤ (z.im + e + 231) ^ 2) : minLift z ≤ e := by
  have := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq h0] at this
  rw [minLift]; linarith

/-- Lifted by at least its least lift, a point is on or above the lower curve. -/
private theorem of_minLift_le {z : ℂ} {e : ℝ} (h : minLift z ≤ e) :
    121 ≤ z.im + e + 231 ∧ 242 * |z.re| + 14641 ≤ (z.im + e + 231) ^ 2 := by
  have h1 := le_add_minLift z
  have h2 := minLift_sq z
  constructor
  · linarith
  · nlinarith

/-- For every positive `s`, a bound for the height of a point lifted by at most its least lift. It
is linear in this height and in `|z.re|`. -/
private theorem minLift_tangent {z : ℂ} {e : ℝ} (h : e ≤ minLift z) (s : ℝ) (hs : 0 < s) :
    2 * s * (z.im + e + 231) ≤ 242 * |z.re| + 14641 + s ^ 2 := by
  have h1 := minLift_sq z
  have : 2 * s * (z.im + e + 231) ≤ 2 * s * (z.im + minLift z + 231) := by
    apply mul_le_mul_of_nonneg_left <;> linarith
  nlinarith [sq_nonneg (z.im + minLift z + 231 - s)]

/-- Lifted by more than its greatest lift, a point of norm at most `160` is above the `x`-axis and
outside the circle. -/
private theorem of_maxLift_lt {z : ℂ} {e : ℝ} (hz : ‖z‖ ≤ 160) (h : maxLift z < e) :
    231 < z.im + e + 231 ∧ 78961 < z.re ^ 2 + (z.im + e + 231) ^ 2 := by
  have hx : z.re ^ 2 ≤ 25600 := by
    have := sq_norm_eq z
    nlinarith [sq_nonneg z.im, norm_nonneg z]
  rw [maxLift] at h
  have h1 : 231 ≤ √(78961 - z.re ^ 2) := by
    apply Real.le_sqrt_of_sq_le; linarith
  have h2 := Real.sq_sqrt (show 0 ≤ 78961 - z.re ^ 2 by linarith)
  constructor
  · linarith
  · nlinarith

/-- A lift that keeps `z` inside the circle is at most the greatest lift of `z`. -/
private theorem le_maxLift {z : ℂ} {e : ℝ} (h : z.re ^ 2 + (z.im + e + 231) ^ 2 ≤ 78961) :
    e ≤ maxLift z := by
  rw [maxLift]
  have := Real.le_sqrt_of_sq_le (show (z.im + e + 231) ^ 2 ≤ 78961 - z.re ^ 2 by linarith)
  linarith

/-- Along a leg, the greatest lift of a later point is at least the least lift of an earlier one. -/
private theorem not_lower_then_upper (h : Leg σ) {a b} (hab : a ≤ b)
    (hb : maxLift (σ b) < minLift (σ a)) : False := by
  have hc := h.length_two_le hab
  have h2 := (of_maxLift_lt (h.norm_le b) hb).2
  have h1 := minLift_sq (σ a)
  set r : ℝ := minLift (σ a) + 231
  have hx := Complex.abs_re_le_norm (σ a)
  -- the first point is at distance `|x| + 121` from the centre, the second one at more than `281`
  have n1 : ‖σ a + r * Complex.I‖ ≤ |(σ a).re| + 121 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_norm_add_mul_I]
    linarith [sq_abs (σ a).re]
  have n2 : 281 < ‖σ b + r * Complex.I‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [sq_norm_add_mul_I]
    linarith
  have n3 := norm_add_le (σ a + r * Complex.I) (σ b - σ a)
  rw [show σ a + r * Complex.I + (σ b - σ a) = σ b + r * Complex.I by ring] at n3
  linarith

/-- Inequalities which cannot hold together. In `not_upper_then_lower` they relate the norm `L` and
the coordinates of a point outside the circle to the length left to come back to the lower curve. -/
private theorem upper_then_lower_aux {L U W μ : ℝ} (hL : 0 ≤ L) (hL' : L ≤ 160) (hμ' : μ ≤ 3 / 5)
    (hV : 0 < W + μ) (h1 : 78961 < U ^ 2 + (231 + μ + W) ^ 2) (h2 : U ^ 2 + W ^ 2 ≤ L ^ 2)
    (c1 : 21 * (231 + μ + W) - 11 * U - 3091 ≤ 23.7066 * (160 - L))
    (c2 : 15 * (231 + μ + W) - 9 * U - 2057 ≤ 17.4929 * (160 - L)) : False := by
  have hZ : 25600 - L ^ 2 < 463.2 * (W + μ) := by
    linarith [mul_nonneg (show 0 ≤ 1.2 - 2 * μ by linarith) hV.le, sq_nonneg μ]
  have t (a b c : ℝ) (hc : 0 ≤ c) (habc : a ^ 2 + b ^ 2 = c ^ 2) : a * U + b * W ≤ c * L :=
    (linear_le_mul_norm (z := ⟨U, W⟩) hc habc.le le_rfl).trans
      (mul_le_mul_of_nonneg_left (norm_le_of_sq_le hL h2) hc)
  rcases le_total 121 L with h | h
  · linarith [mul_nonneg (sub_nonneg.mpr hL') (sub_nonneg.mpr h),
      t 1 0 1 (by norm_num) (by norm_num)]
  have h49 : 49 ≤ L := by
    by_contra! hh
    linarith [t 0 1 1 (by norm_num) (by norm_num), mul_nonneg hL (sub_nonneg.mpr hh.le)]
  rcases le_total L 82 with h' | h'
  · linarith [mul_nonneg (sub_nonneg.mpr h49) (sub_nonneg.mpr h'),
      t 4 3 5 (by norm_num) (by norm_num)]
  rcases le_total L 100 with h'' | h''
  · linarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h''),
      t 15 8 17 (by norm_num) (by norm_num)]
  · linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h''),
      t 40 9 41 (by norm_num) (by norm_num)]

/-- Taking absolute values does not increase the distance between two real numbers. -/
private theorem sq_abs_sub_abs_le (a b : ℝ) : (|a| - |b|) ^ 2 ≤ (a - b) ^ 2 := by
  rw [sq_le_sq]; exact abs_abs_sub_abs_le_abs_sub a b

/-- Along a leg, if the least lift of a later point is at most `3 / 5`, then the greatest lift of an
earlier point is at least that least lift. -/
private theorem not_upper_then_lower (h : Leg σ) {a b} (hab : a ≤ b) (he : minLift (σ b) ≤ 3 / 5)
    (hb : maxLift (σ a) < minLift (σ b)) : False := by
  have hc := h.length_two_le hab
  set e := minLift (σ b) with hee
  have h2 := of_maxLift_lt (h.norm_le a) hb
  -- the tangents of slopes `11 / 21` and `3 / 5`, with `√562 < 23.7066` and `√306 < 17.4929`
  have T1 := minLift_tangent (z := σ b) (e := e) le_rfl 231 (by norm_num)
  have T2 := minLift_tangent (z := σ b) (e := e) le_rfl (605 / 3) (by norm_num)
  have hdiff := sq_abs_sub_abs_le (σ b).re (σ a).re
  have k1 := linear_le_mul_norm (a := 11) (b := -21) (c := 23.7066) (p := |(σ b).re| - |(σ a).re|)
    (q := (σ b).im - (σ a).im) (z := σ b - σ a) (by norm_num) (by norm_num)
    (by rw [Complex.sub_re, Complex.sub_im]; linarith)
  have k2 := linear_le_mul_norm (a := 9) (b := -15) (c := 17.4929) (p := |(σ b).re| - |(σ a).re|)
    (q := (σ b).im - (σ a).im) (z := σ b - σ a) (by norm_num) (by norm_num)
    (by rw [Complex.sub_re, Complex.sub_im]; linarith)
  have hn := sq_norm_eq (σ a)
  have ha := sq_abs (σ a).re
  have hm' : max e 0 ≤ 3 / 5 := max_le he (by norm_num)
  have hme : e ≤ max e 0 := le_max_left _ _
  have hv : ((σ a).im + e - max e 0) ^ 2 ≤ (σ a).im ^ 2 := by
    rcases le_total e 0 with h0 | h0
    · rw [max_eq_right h0, sub_zero]
      exact pow_le_pow_left₀ (by linarith [h2.1]) (by linarith) 2
    · rw [max_eq_left h0]; apply le_of_eq; ring
  exact upper_then_lower_aux (L := ‖σ a‖) (U := |(σ a).re|) (W := (σ a).im + e - max e 0)
    (μ := max e 0) (norm_nonneg _) (h.norm_le a) hm' (by linarith [h2.1])
    (by rw [ha]; convert h2.2 using 2; ring)
    (by rw [ha, hn]; linarith) (by linarith) (by linarith)

/-- A leg has no two points `z` and `w` such that the least lifts of `z` and of `-w` are both at
least `3 / 5`. -/
private theorem not_both_lower (h : Leg σ) {a b} (ha : 3 / 5 ≤ minLift (σ a))
    (hb : 3 / 5 ≤ minLift (-σ b)) : False := by
  -- the tangent of slope `8 / 15`, and the unit vectors `(4888, ±495) / 4913` and `(8, ±15) / 17`
  have T1 := minLift_tangent ha (1815 / 8) (by norm_num)
  have T2 := minLift_tangent hb (1815 / 8) (by norm_num)
  rw [Complex.neg_re, Complex.neg_im, abs_neg] at T2
  have hdiff := sq_abs_sub_abs_le (σ b).re (σ a).re
  have hdiff' := sq_abs_sub_abs_le (σ a).re (σ b).re
  rcases le_total a b with hab | hab
  · have hc := h.length_two_le hab
    have k1 := linear_le_mul_norm (a := 4888) (b := -495) (c := 4913) (p := |(σ a).re|)
      (q := (σ a).im) (z := σ a) (by norm_num) (by norm_num) (by rw [sq_abs])
    have k2 := linear_le_mul_norm (a := 8) (b := 15) (c := 17) (p := |(σ b).re| - |(σ a).re|)
      (q := (σ b).im - (σ a).im) (z := σ b - σ a) (by norm_num) (by norm_num)
      (by rw [Complex.sub_re, Complex.sub_im]; linarith)
    linarith
  · have hc := h.length_two_le hab
    have k1 := linear_le_mul_norm (a := 4888) (b := 495) (c := 4913) (p := |(σ b).re|)
      (q := (σ b).im) (z := σ b) (by norm_num) (by norm_num) (by rw [sq_abs])
    have k2 := linear_le_mul_norm (a := 8) (b := -15) (c := 17) (p := |(σ a).re| - |(σ b).re|)
      (q := (σ a).im - (σ b).im) (z := σ a - σ b) (by norm_num) (by norm_num)
      (by rw [Complex.sub_re, Complex.sub_im]; linarith)
    linarith

/-- Let `e₁` and `e₂` be at least `-110`. Suppose that `z₁` lifted by `e₁` is above the `x`-axis and
outside the circle, that `-z₂` lifted by `e₂` is outside the circle, that the polygon `0, z₁, z₂`
has length at most `l`, where `l ≤ 160`, and that `(231 + e₁) * (231 + e₂) ≤ 281 ^ 2 - l ^ 2`. Then
`150 - l < 2 * e₁ + e₂`, and the quadratic polynomial in `‖z₁‖` written below is positive. -/
private theorem two_exits_length {z₁ z₂ : ℂ} {e₁ e₂ l : ℝ} (hl : ‖z₁‖ + ‖z₂ - z₁‖ ≤ l)
    (hl1 : l ≤ 160) (hq₁ : -110 ≤ e₁) (hq₂ : -110 ≤ e₂)
    (hq : (231 + e₁) * (231 + e₂) ≤ 78961 - l ^ 2)
    (h₁ : 231 < z₁.im + e₁ + 231) (h₁' : 78961 < z₁.re ^ 2 + (z₁.im + e₁ + 231) ^ 2)
    (h₂' : 78961 < z₂.re ^ 2 + (-z₂.im + e₂ + 231) ^ 2) :
    150 - l < 2 * e₁ + e₂ ∧
      0 < (231 + e₁) * ((231 + e₂) ^ 2 - (281 - l) ^ 2 - 2 * (281 - l) * ‖z₁‖) -
        (231 + e₂) * (78961 - (231 + e₁) ^ 2 - ‖z₁‖ ^ 2) := by
  set A := ‖z₁‖ with hA
  have hA0 : 0 ≤ A := norm_nonneg _
  have hn := sq_norm_eq z₁
  rw [← hA] at hn
  -- distances to the centre `(0, 231 + e₂)` of the reflected circle
  have c1 : (281 - l) ^ 2 + 2 * (281 - l) * A < (231 + e₂) ^ 2 - 2 * (231 + e₂) * z₁.im := by
    have n2 : 281 < ‖z₂ + (-(231 + e₂) : ℝ) * Complex.I‖ := by
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      rw [sq_norm_add_mul_I]
      linarith
    have n3 := norm_add_le (z₁ + (-(231 + e₂) : ℝ) * Complex.I) (z₂ - z₁)
    rw [show z₁ + (-(231 + e₂) : ℝ) * Complex.I + (z₂ - z₁) =
      z₂ + (-(231 + e₂) : ℝ) * Complex.I by ring] at n3
    have n4 := pow_lt_pow_left₀ (show 281 - l + A < ‖z₁ + (-(231 + e₂) : ℝ) * Complex.I‖ by
      linarith) (by linarith) two_ne_zero
    rw [sq_norm_add_mul_I] at n4
    linarith
  have u1 : 78961 - (231 + e₁) ^ 2 - A ^ 2 < 2 * (231 + e₁) * z₁.im := by linarith
  have q1 : 0 < 231 + e₁ := by linarith
  have q2 : 0 < 231 + e₂ := by linarith
  have hy : z₁.im ≤ A := (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have hA1 : 281 - (231 + e₁) < A := by
    by_contra! h
    have : (z₁.im + e₁ + 231) ^ 2 + z₁.re ^ 2 ≤ (A + (231 + e₁)) ^ 2 := by
      nlinarith [mul_nonneg q1.le (sub_nonneg.mpr hy)]
    have : (A + (231 + e₁)) ^ 2 ≤ 281 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  have hAl : A ≤ l := by linarith [norm_nonneg (z₂ - z₁)]
  have hΦ : 0 < (231 + e₁) * ((231 + e₂) ^ 2 - (281 - l) ^ 2 - 2 * (281 - l) * A) -
      (231 + e₂) * (78961 - (231 + e₁) ^ 2 - A ^ 2) := by
    have a := mul_lt_mul_of_pos_left c1 q1
    have b := mul_lt_mul_of_pos_left u1 q2
    linarith
  refine ⟨?_, hΦ⟩
  -- the quadratic is nonpositive at `l` and convex, so it is positive at `281 - Q₁`, which is `< A`
  generalize hQ₁ : 231 + e₁ = Q₁ at *
  generalize hQ₂ : 231 + e₂ = Q₂ at *
  have hΦl : Q₁ * (Q₂ ^ 2 - (281 - l) ^ 2 - 2 * (281 - l) * l) -
      Q₂ * (78961 - Q₁ ^ 2 - l ^ 2) ≤ 0 := by
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ Q₁ + Q₂ by linarith)
      (show Q₁ * Q₂ - (78961 - l ^ 2) ≤ 0 by linarith)]
  have hAl' : A < l := by
    rcases hAl.eq_or_lt with h | h
    · rw [h] at hΦ; linarith
    · exact h
  have hΦ0 : 0 < Q₁ * (Q₂ ^ 2 - (281 - l) ^ 2 - 2 * (281 - l) * (281 - Q₁)) -
      Q₂ * (78961 - Q₁ ^ 2 - (281 - Q₁) ^ 2) := by
    have e1 : 0 < l - A := by linarith
    have e2 : 0 < A - (281 - Q₁) := by linarith
    have e3 : 0 < l - (281 - Q₁) := by linarith
    by_contra! hneg
    linarith [mul_nonpos_of_nonneg_of_nonpos e1.le hneg, mul_pos e3 hΦ,
      mul_nonneg e2.le (neg_nonneg.mpr hΦl), mul_pos q2 (mul_pos (mul_pos e2 e1) e3)]
  have hsq : 0 < (Q₂ - 2 * (281 - Q₁) - (281 - l)) * (Q₂ + (281 - l)) := by
    by_contra! hneg
    linarith [mul_nonpos_of_nonneg_of_nonpos q1.le hneg]
  have := pos_of_mul_pos_left hsq (by linarith)
  linarith

/-- Let `e₁` and `e₂` be between `-110` and `3 / 5`. Suppose that a leg has a point which, lifted by
`e₁`, is above the `x`-axis and outside the circle and, later, a point whose opposite, lifted by
`e₂`, is so. If `(231 + e₁) * (231 + e₂) ≤ 231 ^ 2`, then `-10 < 2 * e₁ + e₂` and all the points of
the leg have norm at most `147`. -/
private theorem norm_le_of_two_exits (h : Leg σ) {c d} (hcd : c ≤ d) {e₁ e₂ : ℝ}
    (hq₁ : -110 ≤ e₁) (hq₂ : -110 ≤ e₂) (he₁ : e₁ ≤ 3 / 5) (he₂ : e₂ ≤ 3 / 5)
    (hq : (231 + e₁) * (231 + e₂) ≤ 53361)
    (h₁ : 231 < (σ c).im + e₁ + 231) (h₁' : 78961 < (σ c).re ^ 2 + ((σ c).im + e₁ + 231) ^ 2)
    (h₂ : 231 < -(σ d).im + e₂ + 231)
    (h₂' : 78961 < (σ d).re ^ 2 + (-(σ d).im + e₂ + 231) ^ 2) :
    -10 < 2 * e₁ + e₂ ∧ ∀ t, ‖σ t‖ ≤ 147 := by
  have hl := h.length_two_le hcd
  obtain ⟨hs, hΦ⟩ := two_exits_length hl le_rfl hq₁ hq₂ (by linarith) h₁ h₁' h₂'
  refine ⟨by linarith, ?_⟩
  have hA0 := norm_nonneg (σ c)
  have hB1 := h.norm_le d
  have hAn := sq_norm_eq (σ c)
  have hBn := sq_norm_eq (σ d)
  have hDn := sq_norm_eq (σ d - σ c)
  rw [Complex.sub_re, Complex.sub_im] at hDn
  have hD0 := norm_nonneg (σ d - σ c)
  set A := ‖σ c‖ with hA
  set B := ‖σ d‖ with hB
  set D := ‖σ d - σ c‖ with hD
  have hA95 : A < 95.5 := by
    by_contra! hh
    have hΦl : (231 + e₁) * ((231 + e₂) ^ 2 - (281 - 160) ^ 2 - 2 * (281 - 160) * 160) -
        (231 + e₂) * (78961 - (231 + e₁) ^ 2 - 160 ^ 2) ≤ 0 := by
      linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 462 + e₁ + e₂ by linarith)
        (show (231 + e₁) * (231 + e₂) - 53361 ≤ 0 by linarith)]
    have hA160 : 0 ≤ 160 - A := by linarith
    have g : 242 * (231 + e₁) - (231 + e₂) * (A + 160) ≤ 0 := by
      linarith [mul_nonneg (show 0 ≤ 231 + e₂ by linarith) (sub_nonneg.mpr hh)]
    linarith [mul_nonpos_of_nonneg_of_nonpos hA160 g]
  have hx := abs_le.mp ((Complex.abs_im_le_norm (σ c)))
  rw [← hA] at hx
  have hA49 : 49.4 < A := by
    by_contra! hh
    have : (A + (231 + e₁)) ^ 2 ≤ 281 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith [mul_nonneg (show 0 ≤ 231 + e₁ by linarith) (sub_nonneg.mpr hx.2)]
  have hy1 : 25322.4 - A ^ 2 < 463.2 * (σ c).im := by
    have q1 : (231 + e₁) ^ 2 ≤ 231.6 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hA2 : A ^ 2 ≤ 95.5 ^ 2 := pow_le_pow_left₀ hA0 hA95.le 2
    have p1 : 0 < (σ c).im := by
      by_contra! hneg
      linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 231 + e₁ by linarith) hneg]
    linarith [mul_nonneg p1.le (show 0 ≤ 3 / 5 - e₁ by linarith)]
  have hDA : D ^ 2 ≤ (160 - A) ^ 2 := pow_le_pow_left₀ hD0 (by linarith) 2
  have hB134 : B ≤ 134 := by
    by_contra! hh
    have hB2 : 134 ^ 2 < B ^ 2 := pow_lt_pow_left₀ hh (by norm_num) (by norm_num)
    have hy2 : (25322.4 - B ^ 2 < 463.2 * -(σ d).im) ∨ (25322.4 < B ^ 2 ∧ -0.6 < -(σ d).im) := by
      have q2 : (231 + e₂) ^ 2 ≤ 231.6 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      rcases le_total 0 (-(σ d).im) with hs' | hs'
      · left; linarith [mul_nonneg hs' (show 0 ≤ 3 / 5 - e₂ by linarith)]
      · right
        constructor
        · linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 231 + e₂ by linarith) hs']
        · linarith
    rcases le_total A 57.5 with ha | ha
    · have p := mul_nonneg (sub_nonneg.mpr hA49.le) (sub_nonneg.mpr ha)
      rcases hy2 with hy2 | ⟨hy2, hy2'⟩ <;>
      linarith [sq_nonneg (3 * (σ c).re - (σ d).re), sq_nonneg (3 * (σ c).im - (σ d).im - 150)]
    · have p := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hA95.le)
      rcases hy2 with hy2 | ⟨hy2, hy2'⟩ <;>
      linarith [sq_nonneg (7 / 4 * (σ c).re - (σ d).re),
        sq_nonneg (7 / 4 * (σ c).im - (σ d).im - 80)]
  intro t
  by_contra! ht
  rcases le_total t c with h1 | h1
  · have := h.length_two_le h1
    have := norm_sub_norm_le (σ t) (σ c)
    rw [norm_sub_rev] at this
    linarith
  rcases le_total t d with h2 | h2
  · have := h.length_le c t d h1 h2
    have := norm_sub_norm_le (σ t) (σ d)
    have := norm_sub_norm_le (σ t) (σ c)
    rw [norm_sub_rev (σ t) (σ d)] at *
    linarith
  · have := h.length_le c d t hcd h2
    have := norm_sub_norm_le (σ t) (σ d)
    obtain ⟨hs', -⟩ := two_exits_length (l := 147) (show A + D ≤ 147 by linarith)
      (by norm_num) hq₁ hq₂ (by linarith) h₁ h₁' h₂'
    linarith

/-- Let `e₂` be between `-110` and `3 / 5`. A leg with a point whose opposite, lifted by `e₂`, is
above the `x`-axis and outside the circle lies in the disc of radius `281` about
`-105.6 - 79.2 * I`. -/
private theorem norm_add_le_of_exit (h : Leg σ) {d} {e₂ : ℝ} (hq₂ : -110 ≤ e₂) (he₂ : e₂ ≤ 3 / 5)
    (h₂ : 231 < -(σ d).im + e₂ + 231)
    (h₂' : 78961 < (σ d).re ^ 2 + (-(σ d).im + e₂ + 231) ^ 2) (t) :
    ‖σ t + (105.6 + 79.2 * Complex.I)‖ ≤ 281 := by
  have hre (z : ℂ) : (z + (105.6 + 79.2 * Complex.I)).re = z.re + 105.6 := by
    simp [Complex.add_re, Complex.mul_re]
  have him (z : ℂ) : (z + (105.6 + 79.2 * Complex.I)).im = z.im + 79.2 := by
    simp [Complex.add_im, Complex.mul_im]
  rcases le_total t d with htd | htd
  · have hl := h.length_two_le htd
    have hA := norm_nonneg (σ t)
    have hAn := sq_norm_eq (σ t)
    have hx := (le_abs_self _).trans (Complex.abs_re_le_norm (σ t))
    have hy := (neg_abs_le _).trans' (neg_le_neg (Complex.abs_im_le_norm (σ d - σ t)))
    rw [Complex.sub_im] at hy
    have hA1 : ‖σ t‖ + (σ t).im ≤ 160.6 := by linarith
    apply norm_le_of_sq_le (by norm_num)
    rw [hre, him]
    have hA160 := h.norm_le t
    have hA2 : ‖σ t‖ ^ 2 ≤ 160 ^ 2 := pow_le_pow_left₀ hA hA160 2
    rcases le_total (σ t).im 0 with hs | hs <;> linarith
  · have hl := h.length_two_le htd
    have hB := norm_nonneg (σ d)
    have hBn := sq_norm_eq (σ d)
    have hx := (le_abs_self _).trans (Complex.abs_re_le_norm (σ d))
    have key : ‖σ d + (105.6 + 79.2 * Complex.I)‖ ≤ ‖σ d‖ + 121 := by
      apply norm_le_of_sq_le (by positivity)
      rw [hre, him]
      rcases le_total 93.5 ‖σ d‖ with hb | hb
      · linarith
      · have q2 : (231 + e₂) ^ 2 ≤ 231.6 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have hB2 : ‖σ d‖ ^ 2 ≤ 93.5 ^ 2 := pow_le_pow_left₀ hB hb 2
        have p : (σ d).im < 0 := by
          by_contra! hneg
          linarith [mul_nonneg (show 0 ≤ 231 + e₂ by linarith) hneg]
        linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3 / 5 - e₂ by linarith) p.le,
          mul_nonneg hB (sub_nonneg.mpr hb)]
    have := norm_add_le (σ d + (105.6 + 79.2 * Complex.I)) (σ t - σ d)
    rw [show σ d + (105.6 + 79.2 * Complex.I) + (σ t - σ d) = σ t + (105.6 + 79.2 * Complex.I) by
      ring] at this
    linarith

/-- Let `e₁` and `e₂` be at most `3 / 5` and such that `2 * e₁ + e₂` or `e₁ + 2 * e₂` is at least
`-10`. Suppose that a leg has a point with nonnegative real part and least lift at least `e₁` and,
later, a point whose opposite has least lift at least `e₂`. Then every point `z` of the leg
satisfies the first inequality below, or `62 ≤ z.re`, and even `108 ≤ z.re` if `0 < e₁ + e₂`. -/
private theorem position_of_two_contacts (h : Leg σ) {a b} (hab : a ≤ b) {e₁ e₂ : ℝ}
    (E₁ : e₁ ≤ minLift (σ a)) (E₂ : e₂ ≤ minLift (-σ b)) (hx : 0 ≤ (σ a).re) (he₁ : e₁ ≤ 3 / 5)
    (he₂ : e₂ ≤ 3 / 5) (hc : -10 ≤ 2 * e₁ + e₂ ∨ -10 ≤ e₁ + 2 * e₂) (c) :
    4913 * ‖σ c‖ ≤ 4888 * (σ c).re - 495 * (σ c).im + (4343.6875 - 4830 * e₁ - 4335 * e₂) ∨
      (62 ≤ (σ c).re ∧ (0 < e₁ + e₂ → 108 ≤ (σ c).re)) := by
  -- the tangents of slopes `8 / 15`, `121 / 171` and `121 / 212`
  have T1 := minLift_tangent E₁ (1815 / 8) (by norm_num)
  have T2 := minLift_tangent E₂ (1815 / 8) (by norm_num)
  have T3 := minLift_tangent E₁ 171 (by norm_num)
  have T4 := minLift_tangent E₁ 212 (by norm_num)
  rw [Complex.neg_re, Complex.neg_im, abs_neg] at T2
  rw [abs_of_nonneg hx] at T1 T3 T4
  have w1 := linear_le_mul_norm (a := 4) (b := -3) (c := 5) (p := (σ a).re) (q := (σ a).im)
    (z := σ a) (by norm_num) (by norm_num) le_rfl
  have w1' := linear_le_mul_norm (a := 60) (b := -11) (c := 61) (p := (σ a).re) (q := (σ a).im)
    (z := σ a) (by norm_num) (by norm_num) le_rfl
  have w1x := (le_abs_self _).trans (Complex.abs_re_le_norm (σ a))
  have k2 (u v : ArcParameter) (s : ℝ) (hs : s ^ 2 ≤ 8 ^ 2) :=
    linear_le_mul_norm (a := s) (b := 15) (c := 17) (p := |(σ v).re| - |(σ u).re|)
      (q := (σ v).im - (σ u).im) (z := σ v - σ u) (by norm_num) (by linarith)
      (by rw [Complex.sub_re, Complex.sub_im]; linarith [sq_abs_sub_abs_le (σ v).re (σ u).re])
  have ax : |(σ a).re| = (σ a).re := abs_of_nonneg hx
  have hl2 := h.length_two_le hab
  have k7 := k2 a b 8 (by norm_num)
  rw [ax] at k7
  have hxa : 62 ≤ (σ a).re := by rcases hc with hc | hc <;> linarith
  -- once `|x| ≥ 62` is known, the point must be on the same side
  have side (X : ℝ) (hX : 62 ≤ X) (h1 : X ≤ |(σ c).re|) (h2 : a ≤ c) : X ≤ (σ c).re := by
    rcases le_total 0 (σ c).re with hs | hs
    · rwa [abs_of_nonneg hs] at h1
    · rw [abs_of_nonpos hs] at h1
      have := h.length_two_le h2
      have h3 := (le_abs_self _).trans (Complex.abs_re_le_norm (σ a - σ c))
      rw [norm_sub_rev, Complex.sub_re] at h3
      linarith
  rcases le_total c a with hca | hac
  · left
    have hl := h.length_le c a b hca hab
    have k1 := linear_le_mul_norm (a := 4888) (b := -495) (c := 4913) (p := (σ a).re - (σ c).re)
      (q := (σ a).im - (σ c).im) (z := σ a - σ c) (by norm_num) (by norm_num)
      (by rw [Complex.sub_re, Complex.sub_im])
    have k3 := k2 a b 8 (by norm_num)
    rw [ax] at k3
    linarith
  right
  rcases le_total c b with hcb | hbc
  · have hl := h.length_le a c b hac hcb
    have k3 := k2 a c (-8) (by norm_num)
    have k4 := k2 c b 8 (by norm_num)
    rw [ax] at k3
    constructor
    · apply side 62 le_rfl _ hac
      by_contra! hh
      rcases hc with hc | hc <;> linarith
    · intro hs
      apply side 108 (by norm_num) _ hac
      by_contra! hh
      linarith
  · have hl := h.length_le a b c hab hbc
    have k3 := k2 a b (-8) (by norm_num)
    have k5 := (abs_abs_sub_abs_le_abs_sub (σ b).re (σ c).re).trans' (le_abs_self _)
    have k6 := Complex.abs_re_le_norm (σ b - σ c)
    rw [norm_sub_rev, Complex.sub_re] at k6
    rw [ax] at k3
    constructor
    · apply side 62 le_rfl _ hac
      by_contra! hh
      rcases hc with hc | hc <;> linarith
    · intro hs
      apply side 108 (by norm_num) _ hac
      by_contra! hh
      linarith

/-! ### Rotations of legs -/

/-- The rotation about `0` by the angle `θ`. -/
private noncomputable def rot (θ : ℝ) (z : ℂ) : ℂ := Complex.exp (θ * Complex.I) * z

private theorem rot_re (θ : ℝ) (z : ℂ) : (rot θ z).re = Real.cos θ * z.re - Real.sin θ * z.im := by
  rw [rot, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private theorem rot_im (θ : ℝ) (z : ℂ) : (rot θ z).im = Real.sin θ * z.re + Real.cos θ * z.im := by
  rw [rot, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring

private theorem norm_rot (θ : ℝ) (z : ℂ) : ‖rot θ z‖ = ‖z‖ := by
  rw [rot, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem rot_add (θ φ : ℝ) (z : ℂ) : rot (θ + φ) z = rot φ (rot θ z) := by
  rw [rot, rot, rot, Complex.ofReal_add, add_mul, Complex.exp_add]; ring

private theorem rot_pi (z : ℂ) : rot Real.pi z = -z := by
  rw [rot, Complex.exp_pi_mul_I, neg_one_mul]

/-- Let `z` have norm at most `160` and least lift at most `3 / 5`, and suppose that its norm is at
most `78` or that `0 ≤ z.re` and `0 ≤ z.re + z.im`. Then a rotation by an angle with nonnegative
cosine and sine keeps the least lift at most `3 / 5`. -/
private theorem minLift_rot_le {z : ℂ} (hz : ‖z‖ ≤ 160)
    (h : ‖z‖ ≤ 78 ∨ (0 ≤ z.re ∧ 0 ≤ z.re + z.im)) (hl : minLift z ≤ 3 / 5) {φ : ℝ}
    (hc : 0 ≤ Real.cos φ) (hs : 0 ≤ Real.sin φ) : minLift (rot φ z) ≤ 3 / 5 := by
  have hn := sq_norm_eq (rot φ z)
  rw [norm_rot] at hn
  have hx1 := Complex.abs_re_le_norm (rot φ z)
  have hy1 := abs_le.mp (Complex.abs_im_le_norm (rot φ z))
  rw [norm_rot] at hx1 hy1
  rcases h with h | ⟨h0, h1⟩
  · have hn2 : ‖z‖ ^ 2 ≤ 78 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    have ha := sq_abs (rot φ z).re
    have key : |(rot φ z).re| - (rot φ z).im ≤ 110.6 := by
      by_contra! hh
      have : 110.6 ^ 2 < (|(rot φ z).re| - (rot φ z).im) ^ 2 :=
        pow_lt_pow_left₀ hh (by norm_num) (by norm_num)
      linarith [sq_nonneg (|(rot φ z).re| + (rot φ z).im)]
    have h3 : 0 ≤ |(rot φ z).re| := abs_nonneg _
    apply minLift_le (by linarith)
    have : (|(rot φ z).re| + 121) ^ 2 ≤ ((rot φ z).im + 3 / 5 + 231) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith [sq_nonneg |(rot φ z).re|]
  · obtain ⟨g1, g2⟩ := of_minLift_le hl
    rw [abs_of_nonneg h0] at g2
    have c1 := Real.cos_le_one φ
    rcases le_total 0 z.im with hy | hy
    · have hy' : 0 ≤ (rot φ z).im := by rw [rot_im]; positivity
      apply minLift_le (by linarith)
      have : (231 : ℝ) ^ 2 ≤ ((rot φ z).im + 3 / 5 + 231) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      linarith
    · have hx' : 0 ≤ (rot φ z).re := by
        rw [rot_re]
        linarith [mul_nonneg hc h0, mul_nonneg hs (neg_nonneg.mpr hy)]
      have d1 : (rot φ z).re - z.re ≤ (rot φ z).im - z.im := by
        rw [rot_re, rot_im]
        linarith [mul_nonneg hs h1, mul_nonneg (sub_nonneg.mpr c1)
          (show 0 ≤ z.re - z.im by linarith)]
      have d2 : 0 ≤ (rot φ z).im - z.im := by
        rw [rot_im]
        linarith [mul_nonneg hs h0, mul_nonneg (sub_nonneg.mpr c1) (neg_nonneg.mpr hy)]
      apply minLift_le (by linarith)
      rw [abs_of_nonneg hx']
      linarith [mul_nonneg d2 (show 0 ≤ (rot φ z).im + z.im + 463.2 - 242 by linarith)]

/-! ### Legs which meet the lower curve before and after a half-turn -/

/-- The conclusion of `contactShape_of_two_contacts` on a point `z`: the first inequality below, or
`62 ≤ z.re`. If `P` holds, the constants `4641` and `108` replace `55839` and `62`. -/
private noncomputable def ContactShape (P : Prop) (z : ℂ) : Prop :=
  (4913 * ‖z‖ ≤ 4888 * z.re + 495 * |z.im| + 55839 ∧
    (P → 4913 * ‖z‖ ≤ 4888 * z.re + 495 * |z.im| + 4641)) ∨ (62 ≤ z.re ∧ (P → 108 ≤ z.re))

/-- Let the least lifts of `z` and `-z` be at most `3 / 5`. If `X ≤ z.re` and
`(231.6 - Y) ^ 2 < 242 * X + 14641`, then `|z.im| ≤ Y`. -/
private theorem abs_im_le_of_minLift_le {z : ℂ} {X Y : ℝ} (hX : X ≤ z.re)
    (h : minLift z ≤ 3 / 5) (h' : minLift (-z) ≤ 3 / 5)
    (hXY : (231.6 - Y) ^ 2 < 242 * X + 14641) : |z.im| ≤ Y := by
  obtain ⟨-, g⟩ := of_minLift_le h
  obtain ⟨-, g'⟩ := of_minLift_le h'
  obtain ⟨p, -⟩ := of_minLift_le h
  obtain ⟨p', -⟩ := of_minLift_le h'
  rw [Complex.neg_re, abs_neg] at g'
  rw [Complex.neg_im] at g' p'
  have hx := le_abs_self z.re
  apply abs_le.mpr
  constructor <;> by_contra! hh
  · have : (z.im + 3 / 5 + 231) ^ 2 ≤ (231.6 - Y) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  · have : (-z.im + 3 / 5 + 231) ^ 2 ≤ (231.6 - Y) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith

/-- Let `z` have contact shape, and let the least lifts of `z` and `-z` be at most `3 / 5`. Then
`‖z‖ ≤ 78`, or both `0 ≤ z.re` and `0 ≤ z.re + z.im`, as `minLift_rot_le` requires. -/
private theorem ContactShape.up {P : Prop} {z : ℂ} (hs : ContactShape P z)
    (h : minLift z ≤ 3 / 5) (h' : minLift (-z) ≤ 3 / 5) :
    ‖z‖ ≤ 78 ∨ (0 ≤ z.re ∧ 0 ≤ z.re + z.im) := by
  rcases hs with ⟨hs, -⟩ | ⟨hs, -⟩
  · by_contra! hh
    obtain ⟨hh, h2⟩ := hh
    have hy := Complex.abs_im_le_norm z
    by_cases hx : 0 ≤ z.re
    · have h3 := h2 hx
      have h4 : |z.im| = -z.im := abs_of_neg (by linarith)
      have c := linear_le_mul_norm (a := 20) (b := -21) (c := 29) (p := z.re) (q := z.im) (z := z)
        (by norm_num) (by norm_num) le_rfl
      rw [h4] at hs
      linarith
    · linarith
  · right
    have := (abs_le.mp (abs_im_le_of_minLift_le (Y := 61) hs h h' (by norm_num))).1
    constructor <;> linarith

/-- Let `z` have contact shape, and let the least lifts of `z` and `-z` be at most `3 / 5`. Then
`z`, turned by `π / 2` and lifted by `-97`, is on or above the lower curve. -/
private theorem ContactShape.quarter {P : Prop} {z : ℂ} (hs : ContactShape P z)
    (h : minLift z ≤ 3 / 5) (h' : minLift (-z) ≤ 3 / 5) :
    0 ≤ z.re + 134 ∧ 242 * |z.im| + 14641 ≤ (z.re + 134) ^ 2 := by
  have hY := abs_nonneg z.im
  rcases hs with ⟨hs, -⟩ | ⟨hs, -⟩
  · have c1 := linear_le_mul_norm (a := -7) (b := 24) (c := 25) (p := z.re) (q := |z.im|) (z := z)
      (by norm_num) (by norm_num) (by rw [sq_abs])
    have c2 := linear_le_mul_norm (a := 7) (b := 24) (c := 25) (p := z.re) (q := |z.im|) (z := z)
      (by norm_num) (by norm_num) (by rw [sq_abs])
    constructor
    · linarith
    · by_contra! hh
      rcases le_total z.re 0 with hx | hx <;> linarith [sq_nonneg z.re]
  · have := abs_im_le_of_minLift_le (Y := 61) hs h h' (by norm_num)
    constructor
    · linarith
    · have : (196 : ℝ) ^ 2 ≤ (z.re + 134) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      linarith

/-- Suppose that `P` holds, that `z` has norm at most `160` and contact shape, and that the least
lifts of `z` and `-z` are at most `3 / 5`. Then `z`, turned by the angle with cosine `3 / 5` and
sine `4 / 5` and lifted by `-99`, is on or above the lower curve. -/
private theorem ContactShape.tilt {P : Prop} (hP : P) {z : ℂ} (hz : ‖z‖ ≤ 160)
    (hs : ContactShape P z) (h : minLift z ≤ 3 / 5) (h' : minLift (-z) ≤ 3 / 5) {X Y : ℝ}
    (hX : X = 3 / 5 * z.re - 4 / 5 * z.im) (hY : Y = 4 / 5 * z.re + 3 / 5 * z.im) :
    0 ≤ Y + 132 ∧ 242 * |X| + 14641 ≤ (Y + 132) ^ 2 := by
  have hx : z.re = 3 / 5 * X + 4 / 5 * Y := by rw [hX, hY]; ring
  have hy : z.im = -(4 / 5) * X + 3 / 5 * Y := by rw [hX, hY]; ring
  have hXY : X ^ 2 + Y ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [hX, hY]; ring
  have c (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≤ 1 ^ 2) :=
    linear_le_mul_norm (z := z) one_pos.le hab hXY.le
  rcases hs with ⟨-, hs⟩ | ⟨-, hs⟩
  · have hs := hs hP
    have c1 := c (4 / 5) (3 / 5) (by norm_num)
    have c2 := c (4 / 5) (-(3 / 5)) (by norm_num)
    have c3 := c (-(3 / 5)) (4 / 5) (by norm_num)
    have c4 := c 1 0 (by norm_num)
    have c5 := c (-1) 0 (by norm_num)
    have c6 := c 0 (-1) (by norm_num)
    have hY0 : -120 ≤ Y := by
      by_contra! hh
      rcases le_total z.im 0 with him | him
      · rw [abs_of_nonpos him, hx, hy] at hs; linarith
      · rw [abs_of_nonneg him, hx, hy] at hs; linarith
    refine ⟨by linarith, ?_⟩
    by_contra! hh
    have hh' : 264 * Y + 2783 < 242 * |X| := by linarith [sq_nonneg Y]
    rcases le_total z.im 0 with him | him
    · rw [abs_of_nonpos him, hx, hy] at hs
      rw [hy] at him
      rcases le_total 0 X with h0 | h0
      · rw [abs_of_nonneg h0] at hh'; linarith
      · rw [abs_of_nonpos h0] at hh'; linarith
    · rw [abs_of_nonneg him, hx, hy] at hs
      rw [hy] at him
      rcases le_total 0 X with h0 | h0
      · rw [abs_of_nonneg h0] at hh'; linarith
      · rw [abs_of_nonpos h0] at hh'
        rcases le_total 0 Y with h1 | h1 <;> linarith
  · have hs := hs hP
    have hy2 := abs_le.mp (abs_im_le_of_minLift_le (Y := 30) hs h h' (by norm_num))
    refine ⟨by linarith, ?_⟩
    have h1 : |X| ≤ 3 / 5 * z.re + 24 := by
      rw [abs_le]; constructor <;> linarith
    have h2 : (4 / 5 * z.re + 114) ^ 2 ≤ (Y + 132) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 : 108 ^ 2 ≤ z.re ^ 2 := pow_le_pow_left₀ (by norm_num) hs 2
    linarith

/-! ### Lifts of a turned leg -/

/-- The least lift that puts the leg `σ`, turned by `θ`, on or above the lower curve. -/
private noncomputable def legMin (σ : ArcParameter → ℂ) (θ : ℝ) : ℝ :=
  sSup ((fun t => minLift (rot θ (σ t))) '' univ)
/-- The greatest lift that keeps the leg `σ`, turned by `θ`, on or below the circle. -/
private noncomputable def legMax (σ : ArcParameter → ℂ) (θ : ℝ) : ℝ :=
  sInf ((fun t => maxLift (rot θ (σ t))) '' univ)

private theorem continuous_minLift : Continuous minLift := by unfold minLift; fun_prop
private theorem continuous_maxLift : Continuous maxLift := by unfold maxLift; fun_prop

private theorem continuous_rot (hσ : Continuous σ) :
    Continuous fun p : ℝ × ArcParameter => rot p.1 (σ p.2) := by
  unfold rot; fun_prop

private theorem continuous_rot_left (hσ : Continuous σ) (θ : ℝ) :
    Continuous fun t => rot θ (σ t) :=
  continuous_const.mul hσ

private theorem continuous_legMin (hσ : Continuous σ) : Continuous (legMin σ) :=
  isCompact_univ.continuous_sSup (continuous_minLift.comp (continuous_rot hσ))

private theorem continuous_legMax (hσ : Continuous σ) : Continuous (legMax σ) :=
  isCompact_univ.continuous_sInf (continuous_maxLift.comp (continuous_rot hσ))

/-- The least lift of a turned leg is the largest of the least lifts of its points. -/
private theorem legMin_spec (hσ : Continuous σ) (θ : ℝ) :
    (∃ t, minLift (rot θ (σ t)) = legMin σ θ) ∧ ∀ t, minLift (rot θ (σ t)) ≤ legMin σ θ := by
  have hc : Continuous fun t => minLift (rot θ (σ t)) :=
    continuous_minLift.comp (continuous_rot_left hσ θ)
  obtain ⟨t, -, h1, h2⟩ := isCompact_univ.exists_sSup_image_eq_and_ge univ_nonempty hc.continuousOn
  exact ⟨⟨t, h1.symm⟩, fun s => by rw [legMin, h1]; exact h2 s (mem_univ s)⟩

/-- The greatest lift of a turned leg is the smallest of the greatest lifts of its points. -/
private theorem legMax_spec (hσ : Continuous σ) (θ : ℝ) :
    (∃ t, maxLift (rot θ (σ t)) = legMax σ θ) ∧ ∀ t, legMax σ θ ≤ maxLift (rot θ (σ t)) := by
  have hc : Continuous fun t => maxLift (rot θ (σ t)) :=
    continuous_maxLift.comp (continuous_rot_left hσ θ)
  obtain ⟨t, -, h1, h2⟩ := isCompact_univ.exists_sInf_image_eq_and_le univ_nonempty hc.continuousOn
  exact ⟨⟨t, h1.symm⟩, fun s => by rw [legMax, h1]; exact h2 s (mem_univ s)⟩

/-- A turned leg is a leg. -/
private theorem Leg.turn (h : Leg σ) (θ : ℝ) : Leg fun t => rot θ (σ t) := by
  refine ⟨continuous_rot_left h.continuous θ,
    h.exists_eq_zero.imp fun t ht => by simp [ht, rot], fun a b c hab hbc => ?_⟩
  have e (u v : ℂ) : rot θ u - rot θ v = rot θ (u - v) := by simp only [rot]; ring
  rw [e, e, norm_rot, norm_rot, norm_rot]
  exact h.length_le a b c hab hbc

/-! ### Common lifts of two legs -/

/-- The reflection in the `y`-axis. -/
private noncomputable def mirror (z : ℂ) : ℂ := -(starRingEnd ℂ) z

private theorem mirror_re (z : ℂ) : (mirror z).re = -z.re := by simp [mirror]
private theorem mirror_im (z : ℂ) : (mirror z).im = z.im := by simp [mirror]
private theorem norm_mirror (z : ℂ) : ‖mirror z‖ = ‖z‖ := by simp [mirror]
private theorem mirror_sub (u v : ℂ) : mirror u - mirror v = mirror (u - v) := by
  simp only [mirror, map_sub]; ring
private theorem minLift_mirror (z : ℂ) : minLift (mirror z) = minLift z := by
  rw [minLift, minLift, mirror_re, mirror_im, abs_neg]
private theorem maxLift_mirror (z : ℂ) : maxLift (mirror z) = maxLift z := by
  rw [maxLift, maxLift, mirror_re, mirror_im, neg_sq]
private theorem rot_mirror (θ : ℝ) (z : ℂ) : rot θ (mirror z) = mirror (rot (-θ) z) := by
  apply Complex.ext
  · rw [rot_re, mirror_re, mirror_re, mirror_im, rot_re, Real.cos_neg, Real.sin_neg]; ring
  · rw [rot_im, mirror_im, mirror_re, mirror_im, rot_im, Real.cos_neg, Real.sin_neg]; ring

/-- A reflected leg is a leg. -/
private theorem Leg.reflect (h : Leg σ) : Leg fun t => mirror (σ t) := by
  refine ⟨?_, h.exists_eq_zero.imp fun t ht => by simp [ht, mirror], fun a b c hab hbc => ?_⟩
  · unfold mirror; exact (Complex.continuous_conj.comp h.continuous).neg
  rw [mirror_sub, mirror_sub, norm_mirror, norm_mirror, norm_mirror]
  exact h.length_le a b c hab hbc

private theorem legMin_mirror (σ : ArcParameter → ℂ) (θ : ℝ) :
    legMin (fun t => mirror (σ t)) θ = legMin σ (-θ) := by
  simp only [legMin, rot_mirror, minLift_mirror]

private theorem legMax_mirror (σ : ArcParameter → ℂ) (θ : ℝ) :
    legMax (fun t => mirror (σ t)) θ = legMax σ (-θ) := by
  simp only [legMax, rot_mirror, maxLift_mirror]

private theorem legMin_rot (σ : ArcParameter → ℂ) (θ φ : ℝ) :
    legMin (fun t => rot θ (σ t)) φ = legMin σ (θ + φ) := by
  simp only [legMin, rot_add]

private theorem legMax_rot (σ : ArcParameter → ℂ) (θ φ : ℝ) :
    legMax (fun t => rot θ (σ t)) φ = legMax σ (θ + φ) := by
  simp only [legMax, rot_add]

private theorem rot_two_pi (θ : ℝ) (z : ℂ) : rot (θ + Real.pi + Real.pi) z = rot θ z := by
  rw [rot_add, rot_add, rot_pi, rot_pi, neg_neg]

/-- The least lift of a turned leg has period `2 * π` in the angle. -/
private theorem legMin_period (σ : ArcParameter → ℂ) (θ : ℝ) :
    legMin σ (θ + Real.pi + Real.pi) = legMin σ θ := by simp only [legMin, rot_two_pi]

/-- The greatest lift of a turned leg has period `2 * π` in the angle. -/
private theorem legMax_period (σ : ArcParameter → ℂ) (θ : ℝ) :
    legMax σ (θ + Real.pi + Real.pi) = legMax σ θ := by simp only [legMax, rot_two_pi]

private theorem rot_zero (z : ℂ) : rot 0 z = z := by simp [rot]

/-- If the least lift of a turned leg is at most `3 / 5`, it is at most the greatest lift. -/
private theorem legMin_le_legMax (h : Leg σ) {θ : ℝ} (hθ : legMin σ θ ≤ 3 / 5) :
    legMin σ θ ≤ legMax σ θ := by
  by_contra! hh
  obtain ⟨⟨a, ha⟩, -⟩ := legMin_spec h.continuous θ
  obtain ⟨⟨b, hb⟩, -⟩ := legMax_spec h.continuous θ
  rcases le_total a b with hab | hab
  · exact not_lower_then_upper (h.turn θ) hab (by rw [ha, hb]; exact hh)
  · exact not_upper_then_lower (h.turn θ) hab (by rw [ha]; exact hθ) (by rw [ha, hb]; exact hh)

/-- At one of two opposite angles, the least lift of a turned leg is less than `3 / 5`. -/
private theorem legMin_lt_or_lt (h : Leg σ) (θ : ℝ) :
    legMin σ θ < 3 / 5 ∨ legMin σ (θ + Real.pi) < 3 / 5 := by
  by_contra! hh
  obtain ⟨⟨a, ha⟩, -⟩ := legMin_spec h.continuous θ
  obtain ⟨⟨b, hb⟩, -⟩ := legMin_spec h.continuous (θ + Real.pi)
  apply not_both_lower (h.turn θ) (a := a) (b := b)
  · rw [ha]; exact hh.1
  · rw [rot_add, rot_pi] at hb; rw [hb]; exact hh.2

variable {α γ : ArcParameter → ℂ}

/-- Let `α` and `γ` be legs such that `legMin α 0 ≤ 3 / 5` and `legMax α 0 < legMin γ 0`. If the
least lift of `γ` stays at most `3 / 5` while `γ` is turned from `0` to `Φ`, and is at most the
greatest lift of `α` at `Φ`, then `α` and `γ`, turned by some angle, have a common lift. -/
private theorem exists_common_of_turn (hα : Leg α) (hγ : Leg γ) (h0 : legMin α 0 ≤ 3 / 5)
    (h1 : legMax α 0 < legMin γ 0) {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hl : ∀ φ ∈ Icc 0 Φ, legMin γ φ ≤ 3 / 5) (hr : legMin γ Φ ≤ legMax α Φ) :
    ∃ y, max (legMin α y) (legMin γ y) ≤ min (legMax α y) (legMax γ y) := by
  have hlΦ := hl Φ ⟨hΦ, le_rfl⟩
  have g := legMin_le_legMax hγ hlΦ
  rcases le_total (legMin α Φ) (legMin γ Φ) with h2 | h2
  · exact ⟨Φ, max_le (le_min (legMin_le_legMax hα (h2.trans hlΦ)) (h2.trans g)) (le_min hr g)⟩
  have h3 : legMin α 0 ≤ legMin γ 0 := (legMin_le_legMax hα h0).trans h1.le
  obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc hΦ
    ((continuous_legMin hα.continuous).sub (continuous_legMin hγ.continuous)).continuousOn
    (show (0 : ℝ) ∈ Icc (legMin α 0 - legMin γ 0) (legMin α Φ - legMin γ Φ) from
      ⟨by linarith, by linarith⟩)
  have h4 : legMin α y = legMin γ y := sub_eq_zero.mp hy'
  have h5 := hl y hy
  refine ⟨y, ?_⟩
  rw [h4, max_self]
  exact le_min (h4 ▸ legMin_le_legMax hα (h4 ▸ h5)) (legMin_le_legMax hγ h5)

/-- Let `e₁` and `e₂` be at most `3 / 5` and such that `2 * e₁ + e₂` or `e₁ + 2 * e₂` is at least
`-10`. Suppose that a leg has a point `γ a` with least lift at least `e₁` and a point `γ b` whose
opposite has least lift at least `e₂`, and that the one of these two points which comes first along
the leg has nonnegative real part. Then all the points of the leg have contact shape. -/
private theorem contactShape_of_two_contacts (h : Leg γ) {a b} {e₁ e₂ : ℝ}
    (E₁ : e₁ ≤ minLift (γ a)) (E₂ : e₂ ≤ minLift (-γ b))
    (hx : (a ≤ b ∧ 0 ≤ (γ a).re) ∨ (b ≤ a ∧ 0 ≤ (γ b).re)) (he₁ : e₁ ≤ 3 / 5) (he₂ : e₂ ≤ 3 / 5)
    (hc : -10 ≤ 2 * e₁ + e₂ ∨ -10 ≤ e₁ + 2 * e₂) (c) : ContactShape (0 < e₁ + e₂) (γ c) := by
  rcases hx with ⟨hab, hx⟩ | ⟨hab, hx⟩
  · rcases position_of_two_contacts h hab E₁ E₂ hx he₁ he₂ hc c with k | k
    · left
      have := neg_abs_le (γ c).im
      constructor
      · rcases hc with hc | hc <;> linarith
      · intro hs; linarith
    · exact .inr k
  · have h' := h.reflect.turn Real.pi
    have e (t) : rot Real.pi (mirror (γ t)) = -mirror (γ t) := rot_pi _
    have k := position_of_two_contacts h' hab (e₁ := e₂) (e₂ := e₁)
      (by rw [e, ← minLift_mirror]; convert E₂ using 2; simp [mirror])
      (by rw [e, neg_neg, minLift_mirror]; exact E₁)
      (by rw [e, Complex.neg_re, mirror_re, neg_neg]; exact hx) he₂ he₁
      (hc.symm.imp (fun h => by linarith) fun h => by linarith) c
    rw [e, norm_neg, norm_mirror, Complex.neg_re, Complex.neg_im, mirror_re, mirror_im,
      neg_neg] at k
    rcases k with k | k
    · left
      have := le_abs_self (γ c).im
      constructor
      · rcases hc with hc | hc <;> linarith
      · intro hs; linarith
    · right; rwa [add_comm e₁]

/-- The least lift of a turned leg is at least `-110`. -/
private theorem neg_le_legMin (h : Leg γ) (θ : ℝ) : -110 ≤ legMin γ θ := by
  obtain ⟨t, ht⟩ := h.exists_eq_zero
  have h1 := (legMin_spec h.continuous θ).2 t
  have h2 := le_add_minLift (rot θ (γ t))
  rw [ht, show rot θ 0 = 0 by simp [rot]] at h1 h2
  rw [Complex.zero_im] at h2
  linarith

/-- Let `α` and `γ` be legs such that `legMin α 0 ≤ 3 / 5` and, at the angles `0` and `π`, the
greatest lift of `α` is less than the least lift of `γ`, which is at most `3 / 5`. Let `γ a` and
`γ b` be points which determine the least lifts of `γ` at these two angles. If the one which comes
first along `γ` has nonnegative real part, then `α` and `γ`, turned by some angle, have a common
lift. -/
private theorem exists_common_of_right_contact (hα : Leg α) (hγ : Leg γ)
    (h0 : legMin α 0 ≤ 3 / 5) (h1 : legMax α 0 < legMin γ 0) (h1' : legMin γ 0 ≤ 3 / 5)
    (h2 : legMax α Real.pi < legMin γ Real.pi) (h2' : legMin γ Real.pi ≤ 3 / 5) {a b}
    (ha : minLift (γ a) = legMin γ 0) (hb : minLift (-γ b) = legMin γ Real.pi)
    (hx : (a ≤ b ∧ 0 ≤ (γ a).re) ∨ (b ≤ a ∧ 0 ≤ (γ b).re)) :
    ∃ y, max (legMin α y) (legMin γ y) ≤ min (legMax α y) (legMax γ y) := by
  have g1 := neg_le_legMin hγ 0
  have g2 := neg_le_legMin hγ Real.pi
  -- the two exits of `α`
  obtain ⟨c, hc⟩ := (legMax_spec hα.continuous 0).1
  obtain ⟨d, hd⟩ := (legMax_spec hα.continuous Real.pi).1
  rw [rot_zero] at hc
  rw [rot_pi] at hd
  obtain ⟨c1, c2⟩ := of_maxLift_lt (e := legMin γ 0) (hα.norm_le c) (by rw [hc]; exact h1)
  obtain ⟨d1, d2⟩ := of_maxLift_lt (e := legMin γ Real.pi) (z := -α d)
    (by rw [norm_neg]; exact hα.norm_le d) (by rw [hd]; exact h2)
  rw [Complex.neg_im] at d1 d2
  rw [Complex.neg_re, neg_sq] at d2
  -- bounds for all points of `γ`
  have b1 (t) : minLift (γ t) ≤ 3 / 5 := by
    have := (legMin_spec hγ.continuous 0).2 t
    rw [rot_zero] at this; linarith
  have b2 (t) : minLift (-γ t) ≤ 3 / 5 := by
    have := (legMin_spec hγ.continuous Real.pi).2 t
    rw [rot_pi] at this; linarith
  set e₁ := legMin γ 0 with he₁
  set e₂ := legMin γ Real.pi with he₂
  have up (hs : ∀ t, ContactShape (0 < e₁ + e₂) (γ t)) {φ : ℝ} (hφ : φ ∈ Icc 0 (Real.pi / 2)) :
      legMin γ φ ≤ 3 / 5 := by
    obtain ⟨t, ht⟩ := (legMin_spec hγ.continuous φ).1
    rw [← ht]
    exact minLift_rot_le (hγ.norm_le t) ((hs t).up (b1 t) (b2 t)) (b1 t)
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩)
      (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, Real.pi_pos]))
  rcases le_or_gt ((231 + e₁) * (231 + e₂)) 53361 with hq | hq
  · -- `α` stays close to the midpoint: a quarter turn
    have key : (-10 ≤ 2 * e₁ + e₂ ∨ -10 ≤ e₁ + 2 * e₂) ∧ ∀ t, ‖α t‖ ≤ 147 := by
      rcases le_total c d with hcd | hcd
      · obtain ⟨k1, k2⟩ := norm_le_of_two_exits hα hcd g1 g2 h1' h2' hq c1 c2 d1 d2
        exact ⟨.inl k1.le, k2⟩
      · have h' := hα.reflect.turn Real.pi
        have e (t) : rot Real.pi (mirror (α t)) = -mirror (α t) := rot_pi _
        obtain ⟨k1, k2⟩ := norm_le_of_two_exits h' hcd g2 g1 h2' h1' (by linarith)
          (by simp only [e, Complex.neg_im, mirror_im]; exact d1)
          (by
            simp only [e, Complex.neg_im, Complex.neg_re, mirror_im, mirror_re, neg_neg]
            exact d2)
          (by simp only [e, Complex.neg_im, mirror_im, neg_neg]; exact c1)
          (by
            simp only [e, Complex.neg_im, Complex.neg_re, mirror_im, mirror_re, neg_neg]
            exact c2)
        refine ⟨.inr (by linarith), fun t => ?_⟩
        have := k2 t
        rwa [e, norm_neg, norm_mirror] at this
    have hs := contactShape_of_two_contacts hγ ha.ge hb.ge hx h1' h2' key.1
    refine exists_common_of_turn hα hγ h0 h1 (Φ := Real.pi / 2) (by positivity)
      (fun φ hφ => up hs hφ) ?_
    obtain ⟨t, ht⟩ := (legMin_spec hγ.continuous (Real.pi / 2)).1
    obtain ⟨s, hs'⟩ := (legMax_spec hα.continuous (Real.pi / 2)).1
    rw [← ht, ← hs']
    have l1 : minLift (rot (Real.pi / 2) (γ t)) ≤ -97 := by
      obtain ⟨k1, k2⟩ := (hs t).quarter (b1 t) (b2 t)
      apply minLift_le
      · rw [rot_im, Real.sin_pi_div_two, Real.cos_pi_div_two]; linarith
      · rw [rot_im, rot_re, Real.sin_pi_div_two, Real.cos_pi_div_two]
        rw [show 0 * (γ t).re - 1 * (γ t).im = -(γ t).im by ring, abs_neg]
        linarith
    have l2 : -97 ≤ maxLift (rot (Real.pi / 2) (α s)) := by
      apply le_maxLift
      have n := sq_norm_eq (rot (Real.pi / 2) (α s))
      have n1 := (le_abs_self _).trans (Complex.abs_im_le_norm (rot (Real.pi / 2) (α s)))
      rw [norm_rot] at n n1
      have := pow_le_pow_left₀ (norm_nonneg _) (key.2 s) 2
      linarith [key.2 s]
    exact l1.trans l2
  · -- `γ` is nearly straight
    have hpos : 0 < e₁ + e₂ := by
      by_contra! hh
      linarith [sq_nonneg (e₁ - e₂), sq_nonneg (e₁ + e₂), mul_nonneg (neg_nonneg.mpr hh)
        (show 0 ≤ 924 + (e₁ + e₂) by linarith)]
    have hs := contactShape_of_two_contacts hγ ha.ge hb.ge hx h1' h2' (.inl (by linarith))
    have hcos : Real.cos (Real.arccos (3 / 5)) = 3 / 5 :=
      Real.cos_arccos (by norm_num) (by norm_num)
    have hsin : Real.sin (Real.arccos (3 / 5)) = 4 / 5 := by
      rw [Real.sin_arccos, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    refine exists_common_of_turn hα hγ h0 h1 (Φ := Real.arccos (3 / 5)) (Real.arccos_nonneg _)
      (fun φ hφ => up hs ⟨hφ.1, hφ.2.trans (Real.arccos_le_pi_div_two.mpr (by norm_num))⟩) ?_
    obtain ⟨t, ht⟩ := (legMin_spec hγ.continuous (Real.arccos (3 / 5))).1
    obtain ⟨s, hs'⟩ := (legMax_spec hα.continuous (Real.arccos (3 / 5))).1
    rw [← ht, ← hs']
    have l1 : minLift (rot (Real.arccos (3 / 5)) (γ t)) ≤ -99 := by
      obtain ⟨k1, k2⟩ := (hs t).tilt hpos (hγ.norm_le t) (b1 t) (b2 t)
        (X := (rot (Real.arccos (3 / 5)) (γ t)).re) (Y := (rot (Real.arccos (3 / 5)) (γ t)).im)
        (by rw [rot_re, hcos, hsin]) (by rw [rot_im, hcos, hsin])
      apply minLift_le <;> linarith
    have l2 : -99 ≤ maxLift (rot (Real.arccos (3 / 5)) (α s)) := by
      apply le_maxLift
      have n := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le_of_exit hα g2 h2' d1 d2 s) 2
      rw [sq_norm_eq] at n
      simp [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im] at n
      rw [rot_im, rot_re, hcos, hsin]
      linarith
    exact l1.trans l2

/-- Let `α` and `γ` be legs such that `legMin α 0 ≤ 3 / 5` and, at the angles `0` and `π`, the
greatest lift of `α` is less than the least lift of `γ`, which is at most `3 / 5`. Then `α` and `γ`,
turned by some angle, have a common lift. -/
private theorem exists_common_of_crossing_zero (hα : Leg α) (hγ : Leg γ)
    (h0 : legMin α 0 ≤ 3 / 5) (h1 : legMax α 0 < legMin γ 0) (h1' : legMin γ 0 ≤ 3 / 5)
    (h2 : legMax α Real.pi < legMin γ Real.pi) (h2' : legMin γ Real.pi ≤ 3 / 5) :
    ∃ y, max (legMin α y) (legMin γ y) ≤ min (legMax α y) (legMax γ y) := by
  obtain ⟨a, ha⟩ := (legMin_spec hγ.continuous 0).1
  obtain ⟨b, hb⟩ := (legMin_spec hγ.continuous Real.pi).1
  rw [rot_zero] at ha
  rw [rot_pi] at hb
  have hr (hx : (a ≤ b ∧ 0 ≤ (γ a).re) ∨ (b ≤ a ∧ 0 ≤ (γ b).re)) :=
    exists_common_of_right_contact hα hγ h0 h1 h1' h2 h2' ha hb hx
  have hl (hx : (a ≤ b ∧ (γ a).re ≤ 0) ∨ (b ≤ a ∧ (γ b).re ≤ 0)) :
      ∃ y, max (legMin α y) (legMin γ y) ≤ min (legMax α y) (legMax γ y) := by
    have p1 (σ : ArcParameter → ℂ) : legMin σ (-Real.pi) = legMin σ Real.pi := by
      rw [← legMin_period σ (-Real.pi), neg_add_cancel, zero_add]
    have p2 (σ : ArcParameter → ℂ) :
        legMax σ (-Real.pi) = legMax σ Real.pi := by
      rw [← legMax_period σ (-Real.pi), neg_add_cancel, zero_add]
    have q1 : legMin (fun t => mirror (α t)) 0 = legMin α 0 := by rw [legMin_mirror, neg_zero]
    have q2 : legMin (fun t => mirror (γ t)) 0 = legMin γ 0 := by rw [legMin_mirror, neg_zero]
    have q3 : legMax (fun t => mirror (α t)) 0 = legMax α 0 := by rw [legMax_mirror, neg_zero]
    have q4 : legMin (fun t => mirror (γ t)) Real.pi = legMin γ Real.pi := by rw [legMin_mirror, p1]
    have q5 : legMax (fun t => mirror (α t)) Real.pi = legMax α Real.pi := by rw [legMax_mirror, p2]
    have q6 : minLift (mirror (γ a)) = legMin (fun t => mirror (γ t)) 0 := by
      rw [minLift_mirror, q2, ha]
    have q7 : minLift (-mirror (γ b)) = legMin (fun t => mirror (γ t)) Real.pi := by
      rw [q4, ← hb, ← minLift_mirror (-γ b), show mirror (-γ b) = -mirror (γ b) by simp [mirror]]
    have q8 : (a ≤ b ∧ 0 ≤ (mirror (γ a)).re) ∨ (b ≤ a ∧ 0 ≤ (mirror (γ b)).re) := by
      simpa only [mirror_re, neg_nonneg] using hx
    obtain ⟨y, hy⟩ := exists_common_of_right_contact (α := fun t => mirror (α t))
      (γ := fun t => mirror (γ t)) hα.reflect hγ.reflect (q1.trans_le h0)
      (by rw [q2, q3]; exact h1) (q2.trans_le h1')
      (by rw [q4, q5]; exact h2) (q4.trans_le h2') q6 q7 q8
    refine ⟨-y, ?_⟩
    rwa [legMin_mirror, legMin_mirror, legMax_mirror, legMax_mirror] at hy
  rcases le_total a b with hab | hab
  · exact (le_total 0 (γ a).re).elim (fun hs => hr (.inl ⟨hab, hs⟩)) fun hs => hl (.inl ⟨hab, hs⟩)
  · exact (le_total 0 (γ b).re).elim (fun hs => hr (.inr ⟨hab, hs⟩)) fun hs => hl (.inr ⟨hab, hs⟩)

/-- `exists_common_of_crossing_zero` with the angles `x` and `x + π` instead of `0` and `π`. -/
private theorem exists_common_of_crossing (hα : Leg α) (hγ : Leg γ) (x : ℝ)
    (h0 : legMin α x ≤ 3 / 5) (h1 : legMax α x < legMin γ x) (h1' : legMin γ x ≤ 3 / 5)
    (h2 : legMax α (x + Real.pi) < legMin γ (x + Real.pi))
    (h2' : legMin γ (x + Real.pi) ≤ 3 / 5) :
    ∃ y, max (legMin α y) (legMin γ y) ≤ min (legMax α y) (legMax γ y) := by
  have q1 : legMin (fun t => rot x (α t)) 0 = legMin α x := by rw [legMin_rot, add_zero]
  have q2 : legMin (fun t => rot x (γ t)) 0 = legMin γ x := by rw [legMin_rot, add_zero]
  have q3 : legMax (fun t => rot x (α t)) 0 = legMax α x := by rw [legMax_rot, add_zero]
  have q4 := legMin_rot γ x Real.pi
  have q5 := legMax_rot α x Real.pi
  obtain ⟨y, hy⟩ := exists_common_of_crossing_zero (α := fun t => rot x (α t))
    (γ := fun t => rot x (γ t)) (hα.turn x) (hγ.turn x) (q1.trans_le h0)
    (by rw [q2, q3]; exact h1) (q2.trans_le h1')
    (by rw [q4, q5]; exact h2) (q4.trans_le h2')
  refine ⟨x + y, ?_⟩
  rwa [legMin_rot, legMin_rot, legMax_rot, legMax_rot] at hy

/-- Two legs, turned by a suitable common angle and lifted by a suitable common height, both lie
between the lower curve and the circle. -/
private theorem exists_common_placement (hα : Leg α) (hγ : Leg γ) : ∃ θ e : ℝ, ∀ t,
    (minLift (rot θ (α t)) ≤ e ∧ e ≤ maxLift (rot θ (α t))) ∧
      (minLift (rot θ (γ t)) ≤ e ∧ e ≤ maxLift (rot θ (γ t))) := by
  obtain ⟨θ, hθ⟩ := exists_max_le_min (p := Real.pi) (ε := 3 / 5) (continuous_legMin hα.continuous)
    (continuous_legMin hγ.continuous) (continuous_legMax hα.continuous)
    (continuous_legMax hγ.continuous)
    (legMin_period α) (legMin_period γ) (legMax_period α) (legMax_period γ)
    (fun x hx => legMin_le_legMax hα hx) (fun x hx => legMin_le_legMax hγ hx)
    (legMin_lt_or_lt hα) (legMin_lt_or_lt hγ)
    (fun x a b c d e => exists_common_of_crossing hα hγ x a b c d e)
    (fun x a b c d e => by
      obtain ⟨y, hy⟩ := exists_common_of_crossing hγ hα x a b c d e
      exact ⟨y, by rwa [max_comm, min_comm]⟩)
  refine ⟨θ, max (legMin α θ) (legMin γ θ), fun t => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact ((legMin_spec hα.continuous θ).2 t).trans (le_max_left _ _)
  · exact hθ.trans ((min_le_left _ _).trans ((legMax_spec hα.continuous θ).2 t))
  · exact ((legMin_spec hγ.continuous θ).2 t).trans (le_max_right _ _)
  · exact hθ.trans ((min_le_right _ _).trans ((legMax_spec hγ.continuous θ).2 t))

/-! ### The two halves of a unit arc -/

/-- The arc after the parameter `s`, seen from its point at `s` and enlarged `320` times. -/
private noncomputable def halfAfter (arc : UnitArc) (s t : ArcParameter) : ℂ :=
  320 * (arc.path (max t s) - arc.path s)
/-- The arc before the parameter `s`, traversed backwards, translated and enlarged likewise. -/
private noncomputable def halfBefore (arc : UnitArc) (s t : ArcParameter) : ℂ :=
  320 * (arc.path (min (unitInterval.symm t) s) - arc.path s)

/-- On a set of parameters where the arc has length at most `1 / 2`, the polygon through four
successive points has length at most `1 / 2`. -/
private theorem three_chords_le_half (arc : UnitArc) (S : Set ArcParameter)
    {a b c d : ArcParameter} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) (hS : eVariationOn arc.path S ≤ 1 / 2) :
    dist (arc.path a) (arc.path b) + dist (arc.path b) (arc.path c) +
      dist (arc.path c) (arc.path d) ≤ 1 / 2 := by
  let p : ℕ → ArcParameter
    | 0 => a
    | 1 => b
    | 2 => c
    | _ => d
  have hp : Monotone p := by
    apply monotone_nat_of_le_succ
    rintro (_ | _ | _ | i)
    exacts [hab, hbc, hcd, le_rfl]
  have h := (eVariationOn.sum_le (f := arc.path) (s := S) (n := 3) hp (by
    rintro (_ | _ | _ | i)
    exacts [ha, hb, hc, hd])).trans hS
  have h2 := ENNReal.toReal_mono (by norm_num) h
  simpa [Finset.sum_range_succ, p, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg, dist_comm,
    ENNReal.toReal_ofReal (add_nonneg (add_nonneg dist_nonneg dist_nonneg) dist_nonneg)] using h2

/-- On one side of a parameter, a unit arc has length at most `1 / 2`. -/
private theorem length_le_half_or_le_half (arc : UnitArc) (s : ArcParameter) :
    eVariationOn arc.path (Iic s) ≤ 1 / 2 ∨ eVariationOn arc.path (Ici s) ≤ 1 / 2 := by
  by_contra! hh
  have h1 : eVariationOn arc.path (Iic s) + eVariationOn arc.path (Ici s) ≤ 1 := by
    calc _ ≤ eVariationOn arc.path (Iic s ∪ Ici s) :=
          eVariationOn.add_le_union _ fun _ hx _ hy => le_trans hx hy
      _ ≤ eVariationOn arc.path univ := eVariationOn.mono _ (subset_univ _)
      _ = 1 := arc.length_eq_one
  have h2 := ENNReal.add_lt_add hh.1 hh.2
  rw [ENNReal.add_halves] at h2
  exact absurd h1 (not_le.mpr h2)

/-- Some parameter splits a unit arc into two legs. -/
private theorem exists_midpoint (arc : UnitArc) :
    ∃ s, Leg (halfBefore arc s) ∧ Leg (halfAfter arc s) := by
  have cp := arc.path.continuous
  let S (F : ArcParameter → ArcParameter → ℂ) : Set ArcParameter := {s | ∀ a b c, a ≤ b → b ≤ c →
    ‖F s a‖ + ‖F s b - F s a‖ + ‖F s c - F s b‖ ≤ 160}
  have cS {F : ArcParameter → ArcParameter → ℂ} (hF : ∀ t, Continuous (F · t)) :
      IsClosed (S F) := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le
        (((hF a).norm.add ((hF b).sub (hF a)).norm).add ((hF c).sub (hF b)).norm) continuous_const
  have e (u v w : ℂ) : ‖320 * (u - w) - 320 * (v - w)‖ = 320 * dist u v := by
    rw [dist_eq_norm, show 320 * (u - w) - 320 * (v - w) = 320 * (u - v) by ring, norm_mul]
    norm_num
  have e' (u w : ℂ) : ‖320 * (u - w)‖ = 320 * dist u w := by
    rw [dist_eq_norm, norm_mul]; norm_num
  have hAB : ∀ s, s ∈ S (halfBefore arc) ∨ s ∈ S (halfAfter arc) := by
    intro s
    refine (length_le_half_or_le_half arc s).imp (fun h a b c hab hbc => ?_)
      (fun h a b c hab hbc => ?_)
    · simp only [halfBefore]
      rw [e, e, e']
      have := three_chords_le_half arc (Iic s) (a := min (unitInterval.symm c) s)
        (b := min (unitInterval.symm b) s) (c := min (unitInterval.symm a) s) (d := s)
        (min_le_min_right _ (unitInterval.symm_le_symm.mpr hbc))
        (min_le_min_right _ (unitInterval.symm_le_symm.mpr hab)) (min_le_right _ _)
        (mem_Iic.mpr (min_le_right _ _)) (mem_Iic.mpr (min_le_right _ _))
        (mem_Iic.mpr (min_le_right _ _)) self_mem_Iic h
      linarith
    · simp only [halfAfter]
      rw [e, e, e']
      have := three_chords_le_half arc (Ici s) (a := s) (b := max a s) (c := max b s) (d := max c s)
        (le_max_right _ _) (max_le_max_right _ hab) (max_le_max_right _ hbc)
        self_mem_Ici (mem_Ici.mpr (le_max_right _ _)) (mem_Ici.mpr (le_max_right _ _))
        (mem_Ici.mpr (le_max_right _ _)) h
      linarith [dist_comm (arc.path s) (arc.path (max a s)),
        dist_comm (arc.path (max a s)) (arc.path (max b s)),
        dist_comm (arc.path (max b s)) (arc.path (max c s))]
  have h0 : 0 ∈ S (halfBefore arc) := by
    intro a b c _ _
    simp [halfBefore]
  have h1 : 1 ∈ S (halfAfter arc) := by
    intro a b c _ _
    have (t : ArcParameter) : max t 1 = 1 := max_eq_right t.2.2
    simp [halfAfter, this]
  obtain ⟨s, -, hs, hs'⟩ := isPreconnected_closed_iff.mp (isPreconnected_univ (α := ArcParameter))
    _ _ (cS fun t => by unfold halfBefore; fun_prop) (cS fun t => by unfold halfAfter; fun_prop)
    (fun s _ => hAB s) ⟨0, mem_univ _, h0⟩ ⟨1, mem_univ _, h1⟩
  refine ⟨s, ⟨by unfold halfBefore; fun_prop, ⟨0, ?_⟩, hs⟩,
    ⟨by unfold halfAfter; fun_prop, ⟨0, ?_⟩, hs'⟩⟩
  · rw [halfBefore, unitInterval.symm_zero, min_eq_right (show s ≤ 1 from s.2.2), sub_self,
      mul_zero]
  · rw [halfAfter, max_eq_right (show 0 ≤ s from s.2.1), sub_self, mul_zero]

/-- The cover: the points with `|x| ≤ 1 / 2` between the lower curve and the circle. -/
private noncomputable def region : Set ℂ :=
  {z | |z.re| ≤ 1 / 2 ∧ minLift (320 * z) ≤ 0 ∧ 0 ≤ maxLift (320 * z)}

/-- The region contains a rotated and translated copy of every unit arc. -/
private theorem region_covers : CoversEveryUnitArc region := by
  intro arc
  obtain ⟨s, hα, hγ⟩ := exists_midpoint arc
  obtain ⟨θ, e, h⟩ := exists_common_placement hα hγ
  refine ⟨θ, -(Complex.exp (θ * Complex.I) * arc.path s) + (e / 320 : ℝ) * Complex.I, fun t => ?_⟩
  have key (z : ℂ) (hz : ‖z‖ ≤ 160) (h1 : minLift (rot θ z) ≤ e) (h2 : e ≤ maxLift (rot θ z))
      (hzt : z = 320 * (arc.path t - arc.path s)) :
      move θ (-(Complex.exp (θ * Complex.I) * arc.path s) + (e / 320 : ℝ) * Complex.I)
        (arc.path t) ∈ region := by
    set p := move θ (-(Complex.exp (θ * Complex.I) * arc.path s) + (e / 320 : ℝ) * Complex.I)
      (arc.path t) with hp
    have hq : 320 * p = rot θ z + (e : ℝ) * Complex.I := by
      rw [hp, hzt, move, rot]; push_cast; ring
    have hre : 320 * p.re = (rot θ z).re := by
      have := congrArg Complex.re hq
      simpa using this
    have hre' : (320 * p).re = (rot θ z).re := by rw [hq]; simp
    have him : (320 * p).im = (rot θ z).im + e := by rw [hq]; simp
    refine ⟨?_, ?_, ?_⟩
    · have := (Complex.abs_re_le_norm (rot θ z)).trans_eq (norm_rot θ z)
      rw [← hre, abs_mul] at this
      norm_num at this
      linarith
    · rw [minLift, hre', him]; rw [minLift] at h1; linarith
    · rw [maxLift, hre', him]; rw [maxLift] at h2; linarith
  rcases le_total t s with hts | hts
  · obtain ⟨h1, h2⟩ := (h (unitInterval.symm t)).1
    refine key _ (hα.norm_le _) h1 h2 ?_
    rw [halfBefore, unitInterval.symm_symm, min_eq_left hts]
  · obtain ⟨h1, h2⟩ := (h t).2
    refine key _ (hγ.norm_le _) h1 h2 ?_
    rw [halfAfter, max_eq_left hts]

/-! ### The area of the cover -/

/-- A polynomial whose graph is above the upper boundary of the region. -/
private noncomputable def upperCurve (x : ℝ) : ℝ :=
  (281 * (1 - (320 * x / 281) ^ 2 / 2 - (320 * x / 281) ^ 4 / 8 - (320 * x / 281) ^ 6 / 16) -
    231) / 320 + 1 / 100000
/-- A function whose graph is below the lower boundary of the region. -/
private noncomputable def lowerCurve (x : ℝ) : ℝ :=
  (√(77440 * |x| + 14641) - 231) / 320 - 1 / 100000

/-- The region is between the graphs of `lowerCurve` and `upperCurve`. -/
private theorem region_subset : region ⊆ Complex.measurableEquivRealProd ⁻¹'
    regionBetween lowerCurve upperCurve (Icc (-(1 / 2)) (1 / 2)) := by
  rintro z ⟨hz, h1, h2⟩
  have hre : (320 * z).re = 320 * z.re := by simp
  have him : (320 * z).im = 320 * z.im := by simp
  rw [minLift, hre, him, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 320), ← mul_assoc] at h1
  rw [maxLift, hre, him] at h2
  norm_num at h1
  refine ⟨abs_le.mp hz, ?_, ?_⟩
  · change lowerCurve z.re < z.im
    rw [lowerCurve]; linarith
  · change z.im < upperCurve z.re
    have hs : (320 * z.re / 281) ^ 2 ≤ 1 := by
      have := sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2
      linarith
    have : √(78961 - (320 * z.re) ^ 2) ≤ 281 * (1 - (320 * z.re / 281) ^ 2 / 2 -
        (320 * z.re / 281) ^ 4 / 8 - (320 * z.re / 281) ^ 6 / 16) := by
      set s := (320 * z.re / 281) ^ 2 with hsdef
      have hs0 : 0 ≤ s := sq_nonneg _
      have e4 : (320 * z.re / 281) ^ 4 = s ^ 2 := by rw [hsdef]; ring
      have e6 : (320 * z.re / 281) ^ 6 = s ^ 3 := by rw [hsdef]; ring
      have e2 : 78961 - (320 * z.re) ^ 2 = 281 ^ 2 * (1 - s) := by rw [hsdef]; ring
      rw [e4, e6, e2]
      apply Real.sqrt_le_iff.mpr
      have h2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0 hs
      have h3 : s ^ 3 ≤ 1 := pow_le_one₀ hs0 hs
      constructor
      · linarith
      · have h4 : 0 ≤ s ^ 4 := by positivity
        have h5 : 0 ≤ s ^ 5 := by positivity
        have h6 : 0 ≤ s ^ 6 := by positivity
        linarith
    rw [upperCurve]; linarith

private theorem continuous_upperCurve : Continuous upperCurve := by unfold upperCurve; fun_prop
private theorem continuous_lowerCurve : Continuous lowerCurve := by unfold lowerCurve; fun_prop

/-- The integral of `lowerCurve` over `[0, 1 / 2]`. -/
private theorem integral_lowerCurve_half : ∫ x in (0 : ℝ)..(1 / 2), lowerCurve x =
    ((231 ^ 3 - 121 ^ 3) * (2 / (3 * 77440)) - 231 / 2) / 320 - 1 / 200000 := by
  have hd (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) (1 / 2)) : HasDerivAt
      (fun x => ((77440 * x + 14641) * √(77440 * x + 14641) * (2 / (3 * 77440)) - 231 * x) / 320 -
        x / 100000) (lowerCurve x) x := by
    rw [uIcc_of_le (by norm_num)] at hx
    have hpos : 0 < 77440 * x + 14641 := by linarith [hx.1]
    have h1 : HasDerivAt (fun x : ℝ => 77440 * x + 14641) 77440 x := by
      simpa using ((hasDerivAt_id x).const_mul 77440).add_const 14641
    have h2 := (h1.mul (h1.sqrt hpos.ne')).mul_const (2 / (3 * 77440))
    have h3 := ((h2.sub ((hasDerivAt_id x).const_mul 231)).div_const 320).sub
      ((hasDerivAt_id x).div_const 100000)
    refine HasDerivAt.congr_deriv h3 ?_
    have hs' : 0 < √(77440 * x + 14641) := Real.sqrt_pos.mpr hpos
    have hq : (77440 * x + 14641) * (77440 / (2 * √(77440 * x + 14641))) =
        38720 * √(77440 * x + 14641) := by
      rw [← mul_div_assoc, div_eq_iff (by positivity)]
      have hs := Real.mul_self_sqrt hpos.le
      linear_combination (-77440) * hs
    rw [lowerCurve, abs_of_nonneg hx.1, hq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_lowerCurve.intervalIntegrable _ _)]
  have e1 : √(77440 * (1 / 2) + 14641) = 231 := by
    rw [show (77440 * (1 / 2) + 14641 : ℝ) = 231 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e2 : √(77440 * 0 + 14641) = 121 := by
    rw [show (77440 * 0 + 14641 : ℝ) = 121 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e1, e2]
  norm_num

/-- The integral of `lowerCurve` over `[-1 / 2, 1 / 2]`. -/
private theorem integral_lowerCurve : ∫ x in (-(1 / 2) : ℝ)..(1 / 2), lowerCurve x =
    2 * (((231 ^ 3 - 121 ^ 3) * (2 / (3 * 77440)) - 231 / 2) / 320 - 1 / 200000) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (continuous_lowerCurve.intervalIntegrable _ _) (continuous_lowerCurve.intervalIntegrable _ _)]
  have h : ∫ x in (-(1 / 2) : ℝ)..0, lowerCurve x = ∫ x in (0 : ℝ)..(1 / 2), lowerCurve x := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := 1 / 2) lowerCurve
    rw [neg_zero] at this
    rw [← this]
    simp only [lowerCurve, abs_neg]
  rw [h, integral_lowerCurve_half]; ring

/-- A bound for the integral of `upperCurve` over `[-1 / 2, 1 / 2]`. -/
private theorem integral_upperCurve_le :
    ∫ x in (-(1 / 2) : ℝ)..(1 / 2), upperCurve x ≤ 0.106237 := by
  have hd (x : ℝ) (_ : x ∈ uIcc (-(1 / 2) : ℝ) (1 / 2)) : HasDerivAt
      (fun x => (281 * (x - (320 / 281) ^ 2 * x ^ 3 / 6 - (320 / 281) ^ 4 * x ^ 5 / 40 -
        (320 / 281) ^ 6 * x ^ 7 / 112) - 231 * x) / 320 + x / 100000) (upperCurve x) x := by
    have p (n : ℕ) := hasDerivAt_pow n x
    have h3 := (((((((hasDerivAt_id x).sub (((p 3).const_mul ((320 / 281) ^ 2)).div_const 6)).sub
      (((p 5).const_mul ((320 / 281) ^ 4)).div_const 40)).sub
      (((p 7).const_mul ((320 / 281) ^ 6)).div_const 112)).const_mul 281).sub
      ((hasDerivAt_id x).const_mul 231)).div_const 320).add ((hasDerivAt_id x).div_const 100000)
    refine HasDerivAt.congr_deriv h3 ?_
    rw [upperCurve]
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_upperCurve.intervalIntegrable _ _)]
  norm_num

/-- The region has area at most `0.260437`. -/
private theorem volume_region_le : volume region ≤ ENNReal.ofReal (2604370 / 10000000) := by
  have h1 := measure_mono (μ := volume) region_subset
  refine h1.trans ?_
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_regionBetween continuous_lowerCurve.measurable continuous_upperCurve.measurable
      measurableSet_Icc).nullMeasurableSet]
  have hle : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), lowerCurve x ≤ upperCurve x := by
    intro x hx
    have hz := abs_le.mpr hx
    have h1 : √(77440 * |x| + 14641) ≤ 231 := by
      apply Real.sqrt_le_iff.mpr; constructor <;> linarith
    have hs : (320 * x / 281) ^ 2 ≤ 25600 / 78961 := by
      have := sq_le_sq' hx.1 hx.2
      linarith
    have h2 := pow_le_pow_left₀ (sq_nonneg _) hs 2
    have h3 := pow_le_pow_left₀ (sq_nonneg _) hs 3
    rw [lowerCurve, upperCurve]
    linarith
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
    volume_regionBetween_eq_integral continuous_lowerCurve.continuousOn.integrableOn_Icc
      continuous_upperCurve.continuousOn.integrableOn_Icc measurableSet_Icc hle]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have : ∫ x in (-(1 / 2) : ℝ)..(1 / 2), (upperCurve - lowerCurve) x =
      (∫ x in (-(1 / 2) : ℝ)..(1 / 2), upperCurve x) -
        ∫ x in (-(1 / 2) : ℝ)..(1 / 2), lowerCurve x :=
    intervalIntegral.integral_sub (continuous_upperCurve.intervalIntegrable _ _)
      (continuous_lowerCurve.intervalIntegrable _ _)
  rw [this, integral_lowerCurve]
  have := integral_upperCurve_le
  norm_num at this ⊢
  linarith

/-- **Norwood–Poole universal cover for unit arcs.** There is a nonempty set
$\Omega \subseteq \mathbb{C}$ of area (Lebesgue outer measure) at most $0.260437$ such that every
continuous curve $\gamma : [0, 1] \to \mathbb{C}$ of length exactly $1$ can be moved into $\Omega$
by some rotation followed by a translation.

Source: Optimization Problems, constant 13a, closed claim `nonconvexCoverNorwoodPoole2003`.
-/
theorem nonconvexCoverNorwoodPoole2003_holds : nonconvexCoverNorwoodPoole2003 :=
  ⟨region, ⟨region_covers.nonempty, region_covers⟩, volume_region_le⟩

/-- **Norwood–Poole upper bound for the nonconvex worm cover constant.** Call a nonempty set
$\Omega \subseteq \mathbb{C}$ a universal cover if every continuous curve
$\gamma : [0, 1] \to \mathbb{C}$ of length exactly $1$ can be moved into $\Omega$ by some rotation
followed by a translation, and let the nonconvex worm cover constant be the infimum of the areas
(Lebesgue outer measures) of all universal covers, which is a finite real number. Then the
nonconvex worm cover constant is at most $0.260437$.

Source: Optimization Problems, constant 13a, closed claim
`nonconvexUpperBoundNorwoodPoole2003`.
-/
theorem nonconvexUpperBoundNorwoodPoole2003_holds : nonconvexUpperBoundNorwoodPoole2003 :=
  nonconvexUpperBound_of_cover (by norm_num) nonconvexCoverNorwoodPoole2003_holds

end MoserConvexWormCoverConstant
