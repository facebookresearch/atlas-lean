/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathlibExt.Probability.Independence.IteratedIntegral
import Mathlib.Tactic

/-!
# How strong can a cycle of win rates be?

Model A usually beats model B, B usually beats C, and C usually beats A, as in rock-paper-scissors.
How large can the smallest of the three win rates be? Each model gets a real score, a win is a
strictly higher score, and a tie is a loss for both. When the models are asked the same random
question, so that all scores are functions of one draw, a cycle of $m \ge 2$ models can have every
win rate equal to $1 - 1/m$, and no more. When each pair of models is compared on independent
draws, the smallest win rate of three models is at most $(\sqrt 5 - 1)/2 \approx 0.618$, and this
value is attained.

* `exists_winRate_le_of_shared`: for $m = n + 2 \ge 2$ models asked the same random question, some
  model of the cycle beats the next one with probability at most $1 - 1/m$.
* `winRate_eq_of_latin_square`: on $m \ge 2$ equally likely questions, the scores $k - i$ modulo $m$
  give every model of the cycle the win rate $1 - 1/m$ against the next one.
* `min_winRate_le_of_indepFun`: for three real random variables that are independent in pairs, the
  smallest of the win rates $P(X > Y)$, $P(Y > Z)$, $P(Z > X)$ is at most $(\sqrt 5 - 1)/2$.
* `winRate_eq_of_two_point_laws`: three independent two-point laws with all three win rates equal
  to $(\sqrt 5 - 1)/2$.

**Reading.** Independence makes cycles weaker. Three models asked the same question reach the win
rate $2/3$ all around the cycle; for three models compared on independent draws the smallest win
rate is at most $1/\varphi = (\sqrt 5 - 1)/2 \approx 0.618$, where $\varphi = (1 + \sqrt 5)/2$ is
the golden ratio.
The bound for independent draws assumes only that each of the three pairs is independent; no joint
law of the three scores is needed. For two models the first bound says that one of them beats the
other with probability at most $1/2$. With $p = (\sqrt 5 - 1)/2$, which satisfies $p^2 + p = 1$, the
laws $Y = 0$, $X = 1$ with probability $p$ and $-2$ otherwise, and $Z = -1$ with probability $p$ and
$2$ otherwise give $P(X > Y) = P(Y > Z) = p$ and $P(Z > X) = (1 - p) + p(1 - p) = 1 - p^2 = p$.

## References

* H. Steinhaus and S. Trybuła, *On a paradox in applied probabilities*, Bulletin de l'Académie
  Polonaise des Sciences 7 (1959).
* S. Trybuła, *On the paradox of three random variables*, Zastosowania Matematyki 5 (1961).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace ProbabilityTheory.IntransitiveWinRates


-- The staircase inequality when the crossing weight `t` is small: `t d ≤ 2d - 1`.
private lemma caseA {d t x y : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : (1 - t) * x ≤ 1 - d) (h2 : t * x ≤ d)
    (h3 : (1 - t) * y ≤ d) (hA : t * d ≤ 2 * d - 1) :
    x * y * (1 - t + t ^ 2) ≤ d * ((1 - t) * x + t * y) := by
  have hX : 0 ≤ (1 - t) * x := mul_nonneg (by linarith) hx
  have hW : 0 ≤ (1 - t) * y := mul_nonneg (by linarith) hy
  have key : (1 - t) ^ 2 * (1 - d) * d * (d * ((1 - t) * x + t * y) - x * y * (1 - t + t ^ 2))
      = ((1 - t) * x) * (d - (1 - t) * y) * (d * (1 - t) ^ 2 * (1 - d))
        + ((1 - d) - (1 - t) * x) * ((1 - t) * y) * (d * (1 - t) * t * d)
        + ((1 - t) * x) * ((1 - t) * y) * (d * t * (2 * d - 1 - t * d)) := by ring
  have e1 : 0 ≤ d * (1 - t) ^ 2 * (1 - d) := by
    apply mul_nonneg (mul_nonneg hd0 (sq_nonneg _)); linarith
  have e2 : 0 ≤ d * (1 - t) * t * d :=
    mul_nonneg (mul_nonneg (mul_nonneg hd0 (by linarith)) ht0) hd0
  have e3 : 0 ≤ d * t * (2 * d - 1 - t * d) := by
    apply mul_nonneg (mul_nonneg hd0 ht0); linarith
  have f1 := mul_nonneg (mul_nonneg hX (by linarith : (0:ℝ) ≤ d - (1 - t) * y)) e1
  have f2 := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ (1 - d) - (1 - t) * x) hW) e2
  have f3 := mul_nonneg (mul_nonneg hX hW) e3
  rcases lt_or_eq_of_le ht1 with ht | ht
  · rcases lt_or_eq_of_le hd with hd' | hd'
    · rcases lt_or_eq_of_le hd0 with hd'' | hd''
      · have hpos : 0 < (1 - t) ^ 2 * (1 - d) * d :=
          mul_pos (mul_pos (by nlinarith) (by linarith)) hd''
        by_contra hc
        push Not at hc
        have : (1 - t) ^ 2 * (1 - d) * d *
            (d * ((1 - t) * x + t * y) - x * y * (1 - t + t ^ 2)) < 0 :=
          mul_neg_of_pos_of_neg hpos (by linarith)
        linarith
      · subst hd''; nlinarith
    · subst hd'
      have : (1 - t) * x = 0 := le_antisymm (by linarith) hX
      have hx0 : x = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact h
      subst hx0; nlinarith
  · subst ht
    have : d = 1 := by linarith
    subst this; nlinarith

-- The staircase inequality for the middle weights `2d - 1 < t d < 1 - d`; needs `d² + d ≥ 1`.
private lemma caseC {d t x y : ℝ} (hd0 : 0 ≤ d) (hdd : 1 ≤ d ^ 2 + d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : (1 - t) * x ≤ 1 - d) (h4 : t * y ≤ 1 - d)
    (hB : 2 * d - 1 < t * d) (hC : t * d < 1 - d) :
    x * y * (1 - t + t ^ 2) ≤ d * ((1 - t) * x + t * y) := by
  have hdh : 1 / 2 < d := by nlinarith
  have ht0 : 0 < t := by nlinarith
  have ht1 : t < 1 := by nlinarith
  have ha : 0 < 1 - d := by nlinarith
  have hX : 0 ≤ (1 - t) * x := mul_nonneg (by linarith) hx
  have hW : 0 ≤ t * y := mul_nonneg ht0.le hy
  have hq : 0 ≤ t * (1 - t) * (1 + d) - (1 - d) := by
    have h5 : d ^ 2 * (t * (1 - t) * (1 + d) - (1 - d)) =
        (1 + d) * ((t * d - 2 * d + 1) * (1 - d - t * d)) + (1 - d) * (d ^ 2 + d - 1) := by ring
    have h6 : 0 ≤ (1 + d) * ((t * d - 2 * d + 1) * (1 - d - t * d)) +
        (1 - d) * (d ^ 2 + d - 1) := by
      have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 1 + d)
        (by linarith : (0:ℝ) ≤ t * d - 2 * d + 1)) (by linarith : (0:ℝ) ≤ 1 - d - t * d)
      have := mul_nonneg ha.le (by linarith : (0:ℝ) ≤ d ^ 2 + d - 1)
      nlinarith
    have hd2 : 0 < d ^ 2 := by positivity
    by_contra hc; push Not at hc
    have : d ^ 2 * (t * (1 - t) * (1 + d) - (1 - d)) < 0 := mul_neg_of_pos_of_neg hd2 hc
    linarith
  have key : t * (1 - t) * (1 - d) ^ 2 *
      (d * ((1 - t) * x + t * y) - x * y * (1 - t + t ^ 2))
      = ((1 - t) * x) * ((1 - d) - t * y) * (d * t * (1 - t) * (1 - d))
        + ((1 - d) - (1 - t) * x) * (t * y) * (d * t * (1 - t) * (1 - d))
        + ((1 - t) * x) * (t * y) * ((1 - d) * (t * (1 - t) * (1 + d) - (1 - d))) := by ring
  have e1 : 0 ≤ d * t * (1 - t) * (1 - d) :=
    mul_nonneg (mul_nonneg (mul_nonneg hd0 ht0.le) (by linarith)) ha.le
  have f1 := mul_nonneg (mul_nonneg hX (by linarith : (0:ℝ) ≤ (1 - d) - t * y)) e1
  have f2 := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ (1 - d) - (1 - t) * x) hW) e1
  have f3 := mul_nonneg (mul_nonneg hX hW) (mul_nonneg ha.le hq)
  have hpos : 0 < t * (1 - t) * (1 - d) ^ 2 :=
    mul_pos (mul_pos ht0 (by linarith)) (by positivity)
  by_contra hc; push Not at hc
  have : t * (1 - t) * (1 - d) ^ 2 *
      (d * ((1 - t) * x + t * y) - x * y * (1 - t + t ^ 2)) < 0 :=
    mul_neg_of_pos_of_neg hpos (by linarith)
  linarith

-- The staircase inequality `x y (1 - t + t²) ≤ d ((1 - t) x + t y)` for `d² + d ≥ 1`.
private lemma core {d t x y : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1) (hdd : 1 ≤ d ^ 2 + d)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : (1 - t) * x ≤ 1 - d)
    (h2 : t * x ≤ d) (h3 : (1 - t) * y ≤ d) (h4 : t * y ≤ 1 - d) :
    x * y * (1 - t + t ^ 2) ≤ d * ((1 - t) * x + t * y) := by
  by_cases hA : t * d ≤ 2 * d - 1
  · exact caseA hd0 hd ht0 ht1 hx hy h1 h2 h3 hA
  by_cases hB : 1 - d ≤ t * d
  · have := caseA (t := 1 - t) (x := y) (y := x) hd0 hd (by linarith) (by linarith) hy hx
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · push Not at hA hB
    exact caseC hd0 hdd hx hy h1 h4 hA hB

-- The five-number inequality behind the bound for independent draws.
private lemma pair {p u₁ v₁ u₂ v₂ l : ℝ} (hp0 : 0 ≤ p) (hp : p ^ 2 + p = 1)
    (hu₂ : 0 ≤ u₂) (hu : u₂ ≤ u₁) (hu₁ : u₁ ≤ 1) (hv₁ : 0 ≤ v₁) (hv : v₁ ≤ v₂) (hv₂ : v₂ ≤ 1)
    (h₁ : v₁ ≤ u₁) (h₂ : u₂ ≤ v₂)
    (hq₁ : p < l * u₁ + (1 - l) * v₁) (hq₂ : p < l * u₂ + (1 - l) * v₂) :
    p ^ 2 ≤ u₂ * v₂ + (u₁ - u₂) * v₁ := by
  have hA : u₂ * v₂ + (u₁ - u₂) * v₁ = u₁ * v₁ + u₂ * (v₂ - v₁) := by ring
  rcases eq_or_lt_of_le (add_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂)) with hs | hs
  · have e₁ : u₁ = v₁ := by linarith [sub_nonneg.2 h₁, sub_nonneg.2 h₂]
    subst e₁
    have : p < u₁ := by nlinarith
    nlinarith [mul_nonneg hu₂ (sub_nonneg.2 hv)]
  set s := (u₁ - v₁) + (v₂ - u₂) with hs_def
  set t := (v₂ - u₂) / s with ht_def
  have hts : t * s = v₂ - u₂ := by rw [ht_def]; field_simp
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 h₂) hs.le
  have ht1 : t ≤ 1 := by rw [ht_def, div_le_one hs]; linarith
  have hE : t * (u₁ - v₁) = (1 - t) * (v₂ - u₂) := by
    have : t * s = t * (u₁ - v₁) + t * (v₂ - u₂) := by rw [hs_def]; ring
    nlinarith
  set d := t * u₁ + (1 - t) * u₂ with hd_def
  have hdv : d = t * v₁ + (1 - t) * v₂ := by rw [hd_def]; linarith
  have hdp : p < d := by
    have : d = t * (l * u₁ + (1 - l) * v₁) + (1 - t) * (l * u₂ + (1 - l) * v₂) := by
      rw [hd_def]; linear_combination (1 - l) * hE
    rw [this]
    set m₀ := min (l * u₁ + (1 - l) * v₁ - p) (l * u₂ + (1 - l) * v₂ - p)
    have hm₀ : 0 < m₀ := lt_min (by linarith) (by linarith)
    have e₁ := mul_nonneg ht0 (sub_nonneg.2 (min_le_left (l * u₁ + (1 - l) * v₁ - p)
      (l * u₂ + (1 - l) * v₂ - p)))
    have e₂ := mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 (min_le_right
      (l * u₁ + (1 - l) * v₁ - p) (l * u₂ + (1 - l) * v₂ - p)))
    nlinarith
  have hd1 : d ≤ 1 := by rw [hd_def]; nlinarith
  have hd0 : 0 ≤ d := by linarith
  have hdd : 1 ≤ d ^ 2 + d := by nlinarith
  have hc := core (x := u₁ - u₂) (y := v₂ - v₁) hd0 hd1 hdd ht0 ht1 (by linarith) (by linarith)
    (by rw [hd_def]; linarith) (by rw [hd_def]; nlinarith) (by rw [hdv]; nlinarith)
    (by rw [hdv]; nlinarith)
  have hform : u₂ * v₂ + (u₁ - u₂) * v₁ = d * d + t * (v₂ - v₁) * d + (1 - t) * (u₁ - u₂) * d
      - (u₁ - u₂) * (v₂ - v₁) * (1 - t + t ^ 2) := by
    have h' : u₂ * v₂ + (u₁ - u₂) * v₁ = (t * u₁ + (1 - t) * u₂) * (t * v₁ + (1 - t) * v₂)
        + t * (v₂ - v₁) * (t * u₁ + (1 - t) * u₂) + (1 - t) * (u₁ - u₂) * (t * v₁ + (1 - t) * v₂)
        - (u₁ - u₂) * (v₂ - v₁) * (1 - t + t ^ 2) := by ring
    rw [h', ← hd_def, ← hdv]
  rw [hform]; nlinarith

-- Choice of one weight `l` and two points, one on each side of the diagonal.
private lemma select {G H : ℝ → ℝ} {p : ℝ} (hG0 : ∀ y, 0 ≤ G y) (hG1 : ∀ y, G y ≤ 1)
    (hH0 : ∀ y, 0 ≤ H y) (hH1 : ∀ y, H y ≤ 1)
    (hcover : ∀ l ∈ Icc (0 : ℝ) 1, ∃ y, p < l * G y + (1 - l) * H y)
    (hnot : ∀ y, ¬ (p < G y ∧ p < H y)) :
    ∃ l ∈ Icc (0 : ℝ) 1, ∃ y₁ y₂, H y₁ ≤ G y₁ ∧ G y₂ ≤ H y₂ ∧
      p < l * G y₁ + (1 - l) * H y₁ ∧ p < l * G y₂ + (1 - l) * H y₂ := by
  set A := {l ∈ Icc (0 : ℝ) 1 | ∃ y, H y ≤ G y ∧ p < l * G y + (1 - l) * H y} with hA
  have h1A : (1 : ℝ) ∈ A := by
    obtain ⟨y, hy⟩ := hcover 1 ⟨zero_le_one, le_rfl⟩
    refine ⟨⟨zero_le_one, le_rfl⟩, y, ?_, ?_⟩
    · by_contra h
      exact hnot y ⟨by linarith, by linarith⟩
    · linarith
  have hbdd : BddBelow A := ⟨0, fun l hl => hl.1.1⟩
  set m := sInf A with hm
  have hm0 : 0 ≤ m := le_csInf ⟨1, h1A⟩ (fun l hl => hl.1.1)
  have hm1 : m ≤ 1 := csInf_le hbdd h1A
  have hmA : m ∉ A := by
    rintro ⟨-, y, hyG, hy⟩
    rcases eq_or_lt_of_le hm0 with h0 | h0
    · rw [← h0] at hy
      exact hnot y ⟨by linarith, by linarith⟩
    · set δ := min m ((m * G y + (1 - m) * H y - p) / 2) with hδ
      have hδ0 : 0 < δ := lt_min h0 (by linarith)
      have hδm : δ ≤ m := min_le_left _ _
      have hδv : δ ≤ (m * G y + (1 - m) * H y - p) / 2 := min_le_right _ _
      have hmem : m - δ ∈ A := by
        refine ⟨⟨by linarith, by linarith⟩, y, hyG, ?_⟩
        have hGH : G y - H y ≤ 1 := by linarith [hG1 y, hH0 y]
        nlinarith
      have := csInf_le hbdd hmem
      linarith
  obtain ⟨y, hy⟩ := hcover m ⟨hm0, hm1⟩
  have hyB : G y ≤ H y := by
    by_contra h
    exact hmA ⟨⟨hm0, hm1⟩, y, by linarith, hy⟩
  have hε : 0 < m * G y + (1 - m) * H y - p := by linarith
  obtain ⟨l, hlA, hlt⟩ := exists_lt_of_csInf_lt ⟨1, h1A⟩
    (lt_add_of_pos_right m hε : m < m + (m * G y + (1 - m) * H y - p))
  have hml : m ≤ l := csInf_le hbdd hlA
  obtain ⟨hl, y₁, hy₁G, hy₁⟩ := hlA
  refine ⟨l, hl, y₁, y, hy₁G, hyB, hy₁, ?_⟩
  have hGH : -1 ≤ G y - H y := by linarith [hG0 y, hH1 y]
  nlinarith


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

-- The probability of an event of an independent pair, as an expectation over the first variable.
private lemma measureReal_mem_eq_integral {Y W : Ω → ℝ} (hY : Measurable Y) (hW : Measurable W)
    (hind : IndepFun Y W P) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    P.real {ω | (Y ω, W ω) ∈ S} = ∫ ω, P.real {ω' | (Y ω, W ω') ∈ S} ∂P := by
  set F : ℝ → ℝ → ℝ := fun y w => S.indicator 1 (y, w) with hF_def
  have hF : Measurable (Function.uncurry F) := measurable_one.indicator hS
  have hFb : ∀ a z, |F a z| ≤ 1 := by
    intro a z
    simp only [hF_def, Set.indicator]
    split_ifs <;> simp
  have h := integral_comp_eq_integral_integral_of_indepFun hY hW hind rfl hF hFb
  have hL : P.real {ω | (Y ω, W ω) ∈ S} = ∫ ω, F (Y ω) (W ω) ∂P := by
    change P.real ((fun ω => (Y ω, W ω)) ⁻¹' S) = _
    rw [← integral_indicator_one ((hY.prodMk hW) hS)]
    congr 1
  rw [hL, h]
  congr 1
  funext ω
  have hm : MeasurableSet {z : ℝ | (Y ω, z) ∈ S} := measurable_prodMk_left hS
  have hfun : (fun z => F (Y ω) z) = {z : ℝ | (Y ω, z) ∈ S}.indicator 1 := by
    funext z
    simp [hF_def, Set.indicator]
  rw [hfun, integral_indicator_one hm, map_measureReal_apply hW hm]
  rfl

-- Independence of a pair, for probabilities written as real numbers.
omit [IsProbabilityMeasure P] in
private lemma measureReal_inter_eq_mul {X Z : Ω → ℝ} (hind : IndepFun X Z P) {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    P.real (X ⁻¹' s ∩ Z ⁻¹' t) = P.real (X ⁻¹' s) * P.real (Z ⁻¹' t) := by
  simp only [measureReal_def, hind.measure_inter_preimage_eq_mul s t hs ht, ENNReal.toReal_mul]

-- Two disjoint rectangles under the event that the first variable is larger.
private lemma staircase {X Z : Ω → ℝ} (hX : Measurable X) (hZ : Measurable Z)
    (hind : IndepFun X Z P) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    P.real {ω | y₂ < X ω} * P.real {ω | Z ω < y₂} +
      (P.real {ω | y₁ < X ω} - P.real {ω | y₂ < X ω}) * P.real {ω | Z ω < y₁} ≤
      P.real {ω | Z ω < X ω} := by
  have h1 := measureReal_inter_eq_mul (P := P) hind (measurableSet_Ioi (a := y₂))
    (measurableSet_Iio (a := y₂))
  have h2 := measureReal_inter_eq_mul (P := P) hind (measurableSet_Ioc (a := y₁) (b := y₂))
    (measurableSet_Iio (a := y₁))
  have hd0 : Disjoint (X ⁻¹' Ioc y₁ y₂) (X ⁻¹' Ioi y₂) := by
    rw [Set.disjoint_left]
    intro ω h h'
    simp only [mem_preimage, mem_Ioc, mem_Ioi] at h h'
    exact absurd h' (not_lt.2 h.2)
  have hsplit : P.real {ω | y₁ < X ω} = P.real (X ⁻¹' Ioc y₁ y₂) + P.real {ω | y₂ < X ω} := by
    change P.real (X ⁻¹' Ioi y₁) = P.real (X ⁻¹' Ioc y₁ y₂) + P.real (X ⁻¹' Ioi y₂)
    rw [← measureReal_union hd0 (hX measurableSet_Ioi)]
    · congr 1
      ext ω
      simp only [mem_union, mem_preimage, mem_Ioc]
      constructor
      · intro h
        by_cases h' : X ω ≤ y₂
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr (lt_of_not_ge h')
      · rintro (⟨h, -⟩ | h)
        · exact h
        · exact lt_of_le_of_lt hy h
  have hdisj : Disjoint (X ⁻¹' Ioi y₂ ∩ Z ⁻¹' Iio y₂) (X ⁻¹' Ioc y₁ y₂ ∩ Z ⁻¹' Iio y₁) := by
    rw [Set.disjoint_left]
    intro ω h h'
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioc] at h h'
    exact absurd h.1 (not_lt.2 h'.1.2)
  have hsub : (X ⁻¹' Ioi y₂ ∩ Z ⁻¹' Iio y₂) ∪ (X ⁻¹' Ioc y₁ y₂ ∩ Z ⁻¹' Iio y₁) ⊆
      {ω | Z ω < X ω} := by
    rintro ω (h | h)
    · simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Iio] at h
      exact (mem_ofPred_eq ▸ lt_trans h.2 h.1)
    · simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Iio] at h
      exact (mem_ofPred_eq ▸ lt_trans h.2 h.1.1)
  have hmono := measureReal_mono hsub (measure_ne_top P _)
  rw [measureReal_union hdisj ((hX measurableSet_Ioc).inter (hZ measurableSet_Iio))] at hmono
  rw [h1, h2] at hmono
  have e : P.real {ω | y₁ < X ω} - P.real {ω | y₂ < X ω} = P.real (X ⁻¹' Ioc y₁ y₂) := by
    linarith
  rw [e]
  exact hmono

/-- **For $m \ge 2$ models asked the same random question, some model of the cycle beats the next
one with probability at most $1 - 1/m$.** Let $m = n + 2$ with $n$ a natural number, and let
$X_0, \dots, X_{m-1}$ be measurable real random variables on a probability space, the scores of $m$
models on one random question. Model $i$ beats model $i + 1$ when $X_{i+1} < X_i$, the index $i + 1$
being taken modulo $m$, so that model $m - 1$ plays model $0$; a tie is a loss for both. Then some
$i$ satisfies $P(X_{i+1} < X_i) \le 1 - 1/m$. For $m = 2$ the cycle is model $0$ against model $1$
and model $1$ against model $0$.

Source: derived here. -/
theorem exists_winRate_le_of_shared {n : ℕ} (X : Fin (n + 2) → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) :
    ∃ i, P.real {ω | X (i + 1) ω < X i ω} ≤ 1 - 1 / (n + 2) := by
  set A : Fin (n + 2) → Set Ω := fun i => {ω | X (i + 1) ω < X i ω} with hA_def
  have hA : ∀ i, MeasurableSet (A i) := fun i => measurableSet_lt (hX _) (hX _)
  have hcov : (⋃ i, (A i)ᶜ) = univ := by
    apply eq_univ_of_forall
    intro ω
    by_contra h
    simp only [mem_iUnion, mem_compl_iff, not_exists, not_not] at h
    have hlt : ∑ i, X (i + 1) ω < ∑ i, X i ω :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
    have heq : ∑ i, X (i + 1) ω = ∑ i, X i ω :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 2))) (fun i => X i ω)
    linarith
  have h1 : (1 : ℝ) ≤ ∑ i, P.real (A i)ᶜ := by
    have := measureReal_iUnion_fintype_le (μ := P) (fun i => (A i)ᶜ)
    rwa [hcov, probReal_univ] at this
  simp_rw [probReal_compl_eq_one_sub (hA _)] at h1
  rw [Finset.sum_sub_distrib] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  by_contra hcon
  push Not at hcon
  have hlt : ∑ _i : Fin (n + 2), (1 - 1 / ((n : ℝ) + 2)) < ∑ i, P.real (A i) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hcon i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have hn : (0 : ℝ) < n + 2 := by positivity
  have : ((n + 2 : ℕ) : ℝ) * (1 - 1 / ((n : ℝ) + 2)) = n + 1 := by
    push_cast
    field_simp
    ring
  push_cast at h1 hlt this
  linarith

/-- **On $m \ge 2$ equally likely questions, the scores $k - i$ modulo $m$ give every model of the
cycle the win rate $1 - 1/m$ against the next one.** Let $m = n + 2$ with $n$ a natural number,
draw a question $k \in \{0, \dots, m - 1\}$ uniformly, and let model $i \in \{0, \dots, m - 1\}$
score the residue of $k - i$ modulo $m$, a number in $\{0, \dots, m - 1\}$. Then, for every $i$, the
probability that model $i$ scores strictly more than model $i + 1$, the index being taken modulo
$m$, is $1 - 1/m$.

Source: derived here. -/
theorem winRate_eq_of_latin_square (n : ℕ) (i : Fin (n + 2)) :
    (uniformOn (Set.univ : Set (Fin (n + 2)))).real
      {k | (((k - (i + 1) : Fin (n + 2)) : ℕ) : ℝ) < (((k - i : Fin (n + 2)) : ℕ) : ℝ)} =
      1 - 1 / (n + 2) := by
  have hset : {k : Fin (n + 2) |
      (((k - (i + 1) : Fin (n + 2)) : ℕ) : ℝ) < (((k - i : Fin (n + 2)) : ℕ) : ℝ)} = {i}ᶜ := by
    ext k
    simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, Nat.cast_lt]
    rw [← sub_sub, ← Fin.lt_def, Fin.sub_one_lt_iff,
      Fin.pos_iff_ne_zero, sub_ne_zero]
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (n + 2)))) :=
    isProbabilityMeasure_uniformOn' Set.finite_univ Set.univ_nonempty MeasurableSet.univ
  rw [hset, probReal_compl_eq_one_sub (measurableSet_singleton i), measureReal_def,
    uniformOn_univ, Measure.count_singleton]
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat, ENNReal.toReal_div, ENNReal.toReal_one]
  rw [ENNReal.toReal_add (by simp) (by simp)]
  simp

/-- **For three real random variables that are independent in pairs, the smallest of the win rates
$P(X > Y)$, $P(Y > Z)$ and $P(Z > X)$ is at most $(\sqrt 5 - 1)/2$.** Let $X$, $Y$, $Z$ be
measurable real random variables on a probability space such that $X$ and $Y$ are independent, $Y$
and $Z$ are independent, and $X$ and $Z$ are independent; nothing is assumed on the joint law of
the three. Wins are strict, so that a tie is a loss for both. Then
$\min(P(Y < X), P(Z < Y), P(X < Z)) \le (\sqrt 5 - 1)/2 = 1/\varphi \approx 0.618$, where
$\varphi = (1 + \sqrt 5)/2$ is the golden ratio.

Source: in substance, the bound for three independent random variables is due to S. Trybuła, *On the
paradox of three random variables*, Zastosowania Matematyki 5 (1961); the question is posed in H.
Steinhaus and S. Trybuła, *On a paradox in applied probabilities*, Bulletin de l'Académie Polonaise
des Sciences 7 (1959). Derived here: this proof, written for random variables that are independent
in pairs, which have the same three win rates as independent random variables with the same laws. -/
theorem min_winRate_le_of_indepFun {X Y Z : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hZ : Measurable Z) (hXY : IndepFun X Y P) (hYZ : IndepFun Y Z P) (hXZ : IndepFun X Z P) :
    min (P.real {ω | Y ω < X ω}) (min (P.real {ω | Z ω < Y ω}) (P.real {ω | X ω < Z ω})) ≤
      (√5 - 1) / 2 := by
  set p : ℝ := (√5 - 1) / 2 with hp_def
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h51 : (1 : ℝ) ≤ √5 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hp : p ^ 2 + p = 1 := by rw [hp_def]; nlinarith [h5]
  have hp0 : 0 ≤ p := by rw [hp_def]; linarith
  by_contra hcon
  push Not at hcon
  have ha : p < P.real {ω | Y ω < X ω} := lt_of_lt_of_le hcon (min_le_left _ _)
  have hb : p < P.real {ω | Z ω < Y ω} :=
    lt_of_lt_of_le hcon ((min_le_right _ _).trans (min_le_left _ _))
  have hc : p < P.real {ω | X ω < Z ω} :=
    lt_of_lt_of_le hcon ((min_le_right _ _).trans (min_le_right _ _))
  set G : ℝ → ℝ := fun y => P.real {ω | y < X ω} with hG_def
  set H : ℝ → ℝ := fun y => P.real {ω | Z ω < y} with hH_def
  have hG0 : ∀ y, 0 ≤ G y := fun y => measureReal_nonneg
  have hG1 : ∀ y, G y ≤ 1 := fun y => measureReal_le_one
  have hH0 : ∀ y, 0 ≤ H y := fun y => measureReal_nonneg
  have hH1 : ∀ y, H y ≤ 1 := fun y => measureReal_le_one
  have hGa : Antitone G := fun y y' h =>
    measureReal_mono (fun ω (hω : y' < X ω) => (lt_of_le_of_lt h hω : y < X ω))
  have hHm : Monotone H := fun y y' h =>
    measureReal_mono (fun ω (hω : Z ω < y) => (lt_of_lt_of_le hω h : Z ω < y'))
  have haint : P.real {ω | Y ω < X ω} = ∫ ω, G (Y ω) ∂P :=
    measureReal_mem_eq_integral hY hX hXY.symm (S := {q | q.1 < q.2})
      (measurableSet_lt measurable_fst measurable_snd)
  have hbint : P.real {ω | Z ω < Y ω} = ∫ ω, H (Y ω) ∂P :=
    measureReal_mem_eq_integral hY hZ hYZ (S := {q | q.2 < q.1})
      (measurableSet_lt measurable_snd measurable_fst)
  have hGi : Integrable (fun ω => G (Y ω)) P := by
    refine Integrable.of_bound (hGa.measurable.comp hY).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 _)]
    exact hG1 _
  have hHi : Integrable (fun ω => H (Y ω)) P := by
    refine Integrable.of_bound (hHm.measurable.comp hY).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hH0 _)]
    exact hH1 _
  have hcover : ∀ l ∈ Icc (0 : ℝ) 1, ∃ y, p < l * G y + (1 - l) * H y := by
    intro l hl
    by_contra hno
    push Not at hno
    have hle : ∫ ω, (l * G (Y ω) + (1 - l) * H (Y ω)) ∂P ≤ ∫ _ω, p ∂P :=
      integral_mono ((hGi.const_mul l).add (hHi.const_mul (1 - l))) (integrable_const p)
        (fun ω => hno (Y ω))
    rw [integral_add (hGi.const_mul l) (hHi.const_mul (1 - l)), integral_const_mul,
      integral_const_mul, ← haint, ← hbint, integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hle
    rcases eq_or_lt_of_le hl.1 with h0 | h0
    · rw [← h0] at hle
      linarith
    · nlinarith [mul_pos h0 (sub_pos.2 ha), mul_nonneg (sub_nonneg.2 hl.2) (sub_nonneg.2 hb.le)]
  have hsum : P.real {ω | X ω < Z ω} + P.real {ω | Z ω < X ω} ≤ 1 := by
    rw [← measureReal_union _ (measurableSet_lt hZ hX)]
    · exact measureReal_le_one
    · rw [Set.disjoint_left]
      intro ω h h'
      exact absurd (h : X ω < Z ω) (not_lt.2 (le_of_lt (h' : Z ω < X ω)))
  have hZX : P.real {ω | Z ω < X ω} < p ^ 2 := by linarith
  have hnot : ∀ y, ¬ (p < G y ∧ p < H y) := by
    rintro y ⟨h1, h2⟩
    have hst := staircase hX hZ hXZ (le_refl y)
    have : p * p < G y * H y := mul_lt_mul'' h1 h2 hp0 hp0
    simp only [sub_self, zero_mul, add_zero] at hst
    nlinarith
  obtain ⟨l, -, y₁, y₂, h₁, h₂, hq₁, hq₂⟩ := select hG0 hG1 hH0 hH1 hcover hnot
  rcases le_or_gt y₁ y₂ with hy | hy
  · have hst := staircase hX hZ hXZ hy
    have := pair hp0 hp (hG0 y₂) (hGa hy) (hG1 y₁) (hH0 y₁) (hHm hy) (hH1 y₂) h₁ h₂ hq₁ hq₂
    linarith
  · have e₁ := hGa hy.le
    have e₂ := hHm hy.le
    have hGH : H y₁ = G y₁ := le_antisymm h₁ (by linarith)
    rw [hGH] at hq₁
    have hpG : p < G y₁ := by linarith [show l * G y₁ + (1 - l) * G y₁ = G y₁ by ring]
    exact hnot y₁ ⟨hpG, by linarith⟩

/-- **Three independent two-point laws attain the bound: with $p = (\sqrt 5 - 1)/2$, the scores
$X \in \{1, -2\}$, $Y = 0$ and $Z \in \{-1, 2\}$ have the three win rates $P(X > Y)$, $P(Y > Z)$ and
$P(Z > X)$ equal to $p$.** Let $p = (\sqrt 5 - 1)/2$, so that $1 - p = (3 - \sqrt 5)/2$, and let
$\mu$ be the law on $\{\mathrm{true}, \mathrm{false}\}$ with mass $p$ at true and $1 - p$ at false.
On the triples $\omega = (\omega_0, \omega_1, \omega_2)$ of such values, with the product law $P$ of
three copies of $\mu$, put $X(\omega) = 1$ if $\omega_0$ is true and $X(\omega) = -2$ otherwise,
$Y(\omega) = 0$, and $Z(\omega) = -1$ if $\omega_2$ is true and $Z(\omega) = 2$ otherwise. Then $P$
is a probability measure, $X$, $Y$, $Z$ are mutually independent under $P$, and
$P(Y < X) = P(Z < Y) = P(X < Z) = p$.

Source: in substance, that the bound $p$ is attained by three independent random variables is in H.
Steinhaus and S. Trybuła, *On a paradox in applied probabilities*, Bulletin de l'Académie Polonaise
des Sciences 7 (1959), and S. Trybuła, *On the paradox of three random variables*, Zastosowania
Matematyki 5 (1961). Derived here: these two-point laws, with the computation. -/
theorem winRate_eq_of_two_point_laws (μ : Measure Bool) (X Y Z : (Fin 3 → Bool) → ℝ)
    (hμ : μ = ENNReal.ofReal ((√5 - 1) / 2) • Measure.dirac true +
      ENNReal.ofReal ((3 - √5) / 2) • Measure.dirac false)
    (hX : X = fun ω ↦ if ω 0 then 1 else -2) (hY : Y = fun _ ↦ 0)
    (hZ : Z = fun ω ↦ if ω 2 then -1 else 2) :
    IsProbabilityMeasure (Measure.pi fun _ : Fin 3 ↦ μ) ∧
      iIndepFun ![X, Y, Z] (Measure.pi fun _ : Fin 3 ↦ μ) ∧
      (Measure.pi fun _ : Fin 3 ↦ μ).real {ω | Y ω < X ω} = (√5 - 1) / 2 ∧
      (Measure.pi fun _ : Fin 3 ↦ μ).real {ω | Z ω < Y ω} = (√5 - 1) / 2 ∧
      (Measure.pi fun _ : Fin 3 ↦ μ).real {ω | X ω < Z ω} = (√5 - 1) / 2 := by
  set p : ℝ := (√5 - 1) / 2 with hp_def
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h51 : (1 : ℝ) ≤ √5 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h53 : √5 ≤ 3 := by nlinarith
  have hp : p ^ 2 + p = 1 := by rw [hp_def]; nlinarith [h5]
  have hp0 : 0 ≤ p := by rw [hp_def]; linarith
  have hp1 : p ≤ 1 := by rw [hp_def]; linarith
  have hq : (3 - √5) / 2 = 1 - p := by rw [hp_def]; ring
  rw [hq] at hμ
  have hμt : μ {true} = ENNReal.ofReal p := by rw [hμ]; simp
  have hμf : μ {false} = ENNReal.ofReal (1 - p) := by rw [hμ]; simp
  have : IsProbabilityMeasure μ := by
    constructor
    rw [hμ]
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0 (by linarith)]
    simp
  set P : Measure (Fin 3 → Bool) := Measure.pi fun _ : Fin 3 ↦ μ with hP
  have hcoord : ∀ (j : Fin 3) (b : Bool), P {ω | ω j = b} = μ {b} := by
    intro j b
    have := (measurePreserving_eval (fun _ : Fin 3 ↦ μ) j).map_eq
    rw [← this, Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton b)]
    rfl
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · have hind := iIndepFun_pi (μ := fun _ : Fin 3 ↦ μ)
      (X := ![fun b ↦ if b then (1 : ℝ) else -2, fun _ ↦ 0, fun b ↦ if b then -1 else 2])
      (fun i ↦ (measurable_of_countable _).aemeasurable)
    convert hind using 1
    funext i ω
    fin_cases i <;> simp [hX, hY, hZ]
  · have hs : {ω : Fin 3 → Bool | Y ω < X ω} = {ω | ω 0 = true} := by
      ext ω
      cases h : ω 0 <;> simp [hX, hY, h]
    rw [hs, measureReal_def, hcoord, hμt, ENNReal.toReal_ofReal hp0]
  · have hs : {ω : Fin 3 → Bool | Z ω < Y ω} = {ω | ω 2 = true} := by
      ext ω
      cases h : ω 2 <;> simp [hZ, hY, h]
    rw [hs, measureReal_def, hcoord, hμt, ENNReal.toReal_ofReal hp0]
  · have hbox : P {ω | ω 0 = true ∧ ω 2 = false} = μ {true} * μ {false} := by
      have : {ω : Fin 3 → Bool | ω 0 = true ∧ ω 2 = false} =
          Set.pi univ ![{true}, univ, {false}] := by
        ext ω
        simp [Set.mem_pi, Fin.forall_fin_succ]
      rw [this, hP, Measure.pi_pi]
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, measure_univ, mul_one]
    have hs : {ω : Fin 3 → Bool | X ω < Z ω} =
        {ω | ω 0 = false} ∪ {ω | ω 0 = true ∧ ω 2 = false} := by
      ext ω
      cases h0 : ω 0 <;> cases h2 : ω 2 <;> simp [hX, hZ, h0, h2]
    have hdisj : Disjoint {ω : Fin 3 → Bool | ω 0 = false} {ω | ω 0 = true ∧ ω 2 = false} := by
      rw [Set.disjoint_left]
      intro ω h h'
      simp only [mem_ofPred_eq] at h h'
      rw [h] at h'
      exact Bool.false_ne_true h'.1
    rw [hs, measureReal_union hdisj (by measurability), measureReal_def, measureReal_def, hcoord,
      hbox, hμt, hμf, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0,
      ENNReal.toReal_ofReal (by linarith)]
    nlinarith

end ProbabilityTheory.IntransitiveWinRates
