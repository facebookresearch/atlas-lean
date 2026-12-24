/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.InformationRetrieval.Scoring
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Saturation and diminishing returns of a BM25 term

The frequency varies while the document-length normalization and term coefficient stay fixed.
-/

set_option autoImplicit false

open Filter Topology

namespace Cslib.InformationRetrieval

/-- **BM25 in normalized and unnormalized frequency.** For a nonnegative term frequency and a
positive saturation constant $k$, dividing the term frequency by a positive length-normalization
factor before applying saturation gives the same score as putting that factor in the denominator
of the raw-frequency formula.

Source: Robertson and Zaragoza, [*The Probabilistic Relevance Framework*,
§§3.4.5–3.5.1, equations (3.13)–(3.15), pp. 360–361](https://dmice.ohsu.edu/bedricks/courses/cs635/pdf/robertson_zaragoza_2009.pdf#page=30),
with the numerator factor from §3.5.1. -/
public theorem bm25TermScore_eq_normalized {w tf k b dl avg : ℝ} (ht : 0 ≤ tf) (hk : 0 < k)
    (hB : 0 < bm25LengthNorm b dl avg) :
    let B := bm25LengthNorm b dl avg
    bm25TermScore w tf k b dl avg = (k + 1) * (tf / B) / (k + tf / B) * w ∧
      bm25TermScore w tf k b dl avg = (k + 1) * tf / (k * B + tf) * w := by
  dsimp only
  have h₁ : 0 < tf + k * bm25LengthNorm b dl avg := add_pos_of_nonneg_of_pos ht (mul_pos hk hB)
  have h₂ : 0 < k + tf / bm25LengthNorm b dl avg :=
    add_pos_of_pos_of_nonneg hk (div_nonneg ht hB.le)
  constructor
  · unfold bm25TermScore
    field_simp
    ring
  · unfold bm25TermScore
    rw [add_comm tf]
    ring

/-- **Exact gap below the BM25 saturation value.** With positive saturation parameter and
length factor, and nonnegative term frequency, the gap equals the saturation value times
$kB/(tf+kB)$. The identity itself does not require a positive term coefficient.

Source: Robertson and Zaragoza, [§3.4.4, (3.10); §§3.4.5–3.5.1, (3.15)](https://dmice.ohsu.edu/bedricks/courses/cs635/pdf/robertson_zaragoza_2009.pdf#page=27),
for the saturation formula and numerator convention. The gap identity is derived here. -/
public theorem bm25TermScore_saturation_gap {w tf k b dl avg : ℝ} (ht : 0 ≤ tf) (hk : 0 < k)
    (hB : 0 < bm25LengthNorm b dl avg) :
    (k + 1) * w - bm25TermScore w tf k b dl avg =
      (k + 1) * w * (k * bm25LengthNorm b dl avg) / (tf + k * bm25LengthNorm b dl avg) := by
  have h : 0 < tf + k * bm25LengthNorm b dl avg := add_pos_of_nonneg_of_pos ht (mul_pos hk hB)
  unfold bm25TermScore
  field_simp
  ring

private theorem increment {w x d k b dl avg : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hk : 0 < k)
    (hB : 0 < bm25LengthNorm b dl avg) :
    bm25TermScore w (x + d) k b dl avg - bm25TermScore w x k b dl avg =
      ((k + 1) * w * (k * bm25LengthNorm b dl avg) * d) /
        ((x + k * bm25LengthNorm b dl avg) * (x + d + k * bm25LengthNorm b dl avg)) := by
  have hK := mul_pos hk hB
  have h₁ := add_pos_of_nonneg_of_pos hx hK
  have h₂ := add_pos_of_nonneg_of_pos (add_nonneg hx hd) hK
  unfold bm25TermScore
  field_simp
  ring

/-- **Diminishing returns for BM25 on finite selections.** Give each selected item a
nonnegative contribution to a single term's frequency. With fixed positive length factor,
positive saturation parameter and nonnegative term weight, the score is submodular: the
scores of the union and intersection sum to at most the sum of the two original scores.
Equality holds exactly when the term weight is zero or one exclusive part contributes no
frequency.

Source: Robertson and Zaragoza, [§§3.4.4–3.5.1, (3.10) and (3.15)](https://dmice.ohsu.edu/bedricks/courses/cs635/pdf/robertson_zaragoza_2009.pdf#page=27),
for the scalar frequency formula. The finite-set inequality and equality criterion are not
stated there and are proved here for fixed normalization. -/
public theorem bm25TermScore_submodular {ι : Type*} [DecidableEq ι] {w k b dl avg : ℝ}
    (hw : 0 ≤ w) (hk : 0 < k) (hB : 0 < bm25LengthNorm b dl avg)
    (weight : ι → ℝ) (hn : ∀ i, 0 ≤ weight i) (A B : Finset ι) :
    let score := fun S : Finset ι => bm25TermScore w (∑ i ∈ S, weight i) k b dl avg
    score (A ∪ B) + score (A ∩ B) ≤ score A + score B ∧
      (score (A ∪ B) + score (A ∩ B) = score A + score B ↔
        w = 0 ∨ ∑ i ∈ A \ B, weight i = 0 ∨ ∑ i ∈ B \ A, weight i = 0) := by
  let x := ∑ i ∈ A ∩ B, weight i
  let y := ∑ i ∈ B, weight i
  let d := ∑ i ∈ A \ B, weight i
  have hx : 0 ≤ x := Finset.sum_nonneg fun i _ => hn i
  have hd : 0 ≤ d := Finset.sum_nonneg fun i _ => hn i
  have hxy : x ≤ y := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun i _ _ => hn i)
  have ha : (∑ i ∈ A, weight i) = x + d :=
    (Finset.sum_inter_add_sum_sdiff A B weight).symm
  have hu : (∑ i ∈ A ∪ B, weight i) = y + d := by
    have H := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := weight)
    change _ + x = _ + y at H
    linarith only [H, ha]
  let e := ∑ i ∈ B \ A, weight i
  have he : 0 ≤ e := Finset.sum_nonneg fun i _ => hn i
  have hy_sum : y = x + e := by
    simpa only [x, y, e, Finset.inter_comm B A] using
      (Finset.sum_inter_add_sum_sdiff B A weight).symm
  have hK := mul_pos hk hB
  have hn₀ : 0 ≤ (k + 1) * w * (k * bm25LengthNorm b dl avg) * d := by positivity
  let C := k * bm25LengthNorm b dl avg
  have hy := hx.trans hxy
  have hden : (x + C) * (x + d + C) ≤ (y + C) * (y + d + C) := by
    exact mul_le_mul (add_le_add hxy le_rfl) (add_le_add (add_le_add hxy le_rfl) le_rfl)
      (add_nonneg (add_nonneg hx hd) hK.le) (add_nonneg hy hK.le)
  have inc : bm25TermScore w (y + d) k b dl avg - bm25TermScore w y k b dl avg ≤
      bm25TermScore w (x + d) k b dl avg - bm25TermScore w x k b dl avg := by
    rw [increment hy hd hk hB, increment hx hd hk hB]
    exact div_le_div_of_nonneg_left hn₀ (by positivity) hden
  dsimp only
  rw [hu, ha]
  refine ⟨by linarith only [inc], ?_⟩
  change bm25TermScore w (y + d) k b dl avg + bm25TermScore w x k b dl avg =
    bm25TermScore w (x + d) k b dl avg + bm25TermScore w y k b dl avg ↔ w = 0 ∨ d = 0 ∨ e = 0
  constructor
  · intro eq
    by_contra! h
    obtain ⟨hw', hd', he'⟩ := h
    have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd')
    have hwpos : 0 < w := lt_of_le_of_ne hw (Ne.symm hw')
    have hlt : x < y := by linarith [lt_of_le_of_ne he (Ne.symm he')]
    have hden' : (x + C) * (x + d + C) < (y + C) * (y + d + C) := by
      calc (x + C) * (x + d + C) < (y + C) * (x + d + C) := by gcongr
           _ ≤ (y + C) * (y + d + C) := by gcongr
    have strict : bm25TermScore w (y + d) k b dl avg - bm25TermScore w y k b dl avg <
        bm25TermScore w (x + d) k b dl avg - bm25TermScore w x k b dl avg := by
      rw [increment hy hd hk hB, increment hx hd hk hB]
      exact div_lt_div_of_pos_left (by positivity) (by positivity) hden'
    linarith only [strict, eq]
  · rintro (rfl | hd' | he')
    · simp [bm25TermScore]
    · simp [hd', add_comm]
    · simp [hy_sum, he']

/-- With positive saturation parameter `k1`, `0 ≤ b ≤ 1`, nonnegative document
length, positive average length, positive length normalization, and positive
term weight `w`, the BM25 term score is nonnegative and strictly below
`(k1 + 1) * w` at every nonnegative real term frequency, and tends to that
value as term frequency tends to infinity.

Writing `B = bm25LengthNorm b docLen avgLen` and `tf' = tf / B`, the reused
`bm25TermScore w tf k1 b docLen avgLen` equals both
`((k1 + 1) * tf' / (k1 + tf')) * w` and
`((k1 + 1) * tf / (k1 * B + tf)) * w` on this domain.

Sources: Robertson and Zaragoza, *The Probabilistic Relevance Framework:
BM25 and Beyond* (2009), §§3.4.2, 3.4.4–3.4.5, equations (3.10), (3.12)–(3.15),
and §3.5.1; Manning, Raghavan and Schütze, *Introduction to Information
Retrieval* (2008), §11.4.3, including the remark after equation (85) in the
online edition on potentially negative IDF. The weight here is strictly positive. -/
public theorem bm25TermScore_strict_saturation_and_tendsto
    {w k1 b docLen avgLen : ℝ} (hk1 : 0 < k1)
    (hb_nonneg : 0 ≤ b) (hb_le_one : b ≤ 1) (hdocLen : 0 ≤ docLen)
    (havgLen : 0 < avgLen) (hnorm : 0 < bm25LengthNorm b docLen avgLen)
    (hw : 0 < w) :
    (∀ tf : ℝ, 0 ≤ tf →
      0 ≤ bm25TermScore w tf k1 b docLen avgLen ∧
        bm25TermScore w tf k1 b docLen avgLen < (k1 + 1) * w) ∧
      Filter.Tendsto (fun tf : ℝ => bm25TermScore w tf k1 b docLen avgLen)
        Filter.atTop (𝓝 ((k1 + 1) * w)) := by
  -- The model range gives nonnegativity, and the separate `hnorm` condition excludes
  -- the zero-normalization boundary (full normalization of an empty document).
  have hB₀ : 0 ≤ bm25LengthNorm b docLen avgLen :=
    add_nonneg (sub_nonneg.mpr hb_le_one) (mul_nonneg hb_nonneg (div_nonneg hdocLen havgLen.le))
  let C := k1 * bm25LengthNorm b docLen avgLen
  let M := (k1 + 1) * w
  have hc : 0 < C := mul_pos hk1 (lt_of_le_of_ne hB₀ hnorm.ne)
  have hm : 0 < M := mul_pos (by linarith) hw
  constructor
  · intro tf ht
    refine ⟨(bm25TermScore_nonneg_le_saturation hw.le ht hk1 hnorm).1, ?_⟩
    have gap := bm25TermScore_saturation_gap (w := w) ht hk1 hnorm
    apply sub_pos.mp
    rw [gap]
    exact div_pos (mul_pos hm hc) (add_pos_of_nonneg_of_pos ht hc)
  · have denom : Tendsto (fun t : ℝ => t + C) atTop atTop :=
      tendsto_atTop_add_const_right _ C tendsto_id
    have rem : Tendsto (fun t : ℝ => M * C / (t + C)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using
        denom.inv_tendsto_atTop.const_mul (M * C)
    have lim := (tendsto_const_nhds (x := M)).sub rem
    simp only [sub_zero] at lim
    apply lim.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h := bm25TermScore_saturation_gap (w := w) ht hk1 hnorm
    dsimp [M, C]
    linarith

end Cslib.InformationRetrieval
