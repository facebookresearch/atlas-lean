/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Geometric
public import MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositions

/-!
# Expected symmetric peaks and valleys in geometric words

This module proves `MetaMathlibExt.integral_symmetricPeakValley_geometric`: for `n ≥ 2`,
`0 < p < 1` and `q = 1 - p`, and independent geometric random variables `X₁, …, Xₙ` on
`{0, 1, 2, …}` with `Pr(Xᵢ = k) = qᵏ p`, the expected number of symmetric peaks and valleys
and the expected symmetric peak height sum and valley depth sum of the word `X₁ X₂ ⋯ Xₙ`.

The proof peels two coordinates at a time off the product measure, evaluates the head
triple by Fubini and geometric series summation, and closes by induction on `n`.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
Theorem 5.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MetaMathlibExt

/-- Peel the head off `List.ofFn` as `Fin.tail`. -/
private lemma ofFn_tail {α : Type*} {n : ℕ} (x : Fin (n + 1) → α) :
    List.ofFn x = x 0 :: List.ofFn (Fin.tail x) := by
  conv_lhs => rw [List.ofFn_succ]
  rfl

/-- The lintegral against a geometric measure is the weighted tsum. -/
private lemma lintegral_geometricMeasure (p : unitInterval) (hp0 : p ≠ 0) (F : ℕ → ℝ≥0∞) :
    ∫⁻ t, F t ∂(geometricMeasure p)
      = ∑' t, ENNReal.ofReal ((1 - (p : ℝ)) ^ t * (p : ℝ)) * F t := by
  rw [geometricMeasure_eq hp0, lintegral_sum_measure]
  congr with t
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- From base value and recurrence to the closed form. -/
private lemma lintegral_stat_of_recurrence (L : ℕ → ℝ≥0∞) (V : ℝ≥0∞)
    (h0 : L 2 = 0) (hR : ∀ m, L (((m + 1) + 1) + 1) = V + L ((m + 1) + 1))
    (m : ℕ) : L (m + 2) = (m : ℝ≥0∞) * V := by
  induction m with
  | zero =>
    change L 2 = _
    rw [h0]
    simp
  | succ m IH =>
    change L (((m + 1) + 1) + 1) = _
    rw [hR, (rfl : (m + 1) + 1 = m + 2), IH]
    push_cast
    ring

/-- Forward evaluation of the peel-one-coordinate equivalence. -/
private lemma piFinSuccAbove_zero_apply {k : ℕ} (x : Fin (k + 1) → ℕ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℕ) 0) x
      = (x 0, Fin.tail x) := by
  simp only [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_zero,
    Fin.consEquiv_symm_apply]

/-- Measure preservation of the peel, with the constant family folded. -/
private lemma measurePreserving_peel (p : unitInterval) (k : ℕ) :
    MeasurePreserving
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℕ) 0)
      (Measure.pi fun _ : Fin (k + 1) => geometricMeasure p)
      ((geometricMeasure p).prod
        (Measure.pi fun _ : Fin k => geometricMeasure p)) :=
  measurePreserving_piFinSuccAbove _ 0

/-- The two-coordinate peel: abstract recurrence for list statistics. -/
private lemma lintegral_stat_recurrence
    (p : unitInterval)
    (S : List ℕ → ℕ) (h : ℕ → ℕ → ℕ → ℕ)
    (hS : ∀ a b c t, S (a :: b :: c :: t) = h a b c + S (b :: c :: t))
    (V : ℝ≥0∞)
    (Hval : ∀ m, ∫⁻ y : Fin (m + 1) → ℕ, ∫⁻ b, ∫⁻ a,
      (((h a b (y 0) : ℕ)) : ℝ≥0∞) ∂(geometricMeasure p) ∂(geometricMeasure p)
        ∂(Measure.pi fun _ : Fin (m + 1) => geometricMeasure p) = V)
    (m : ℕ) :
    ∫⁻ x : Fin (((m + 1) + 1) + 1) → ℕ, (((S (List.ofFn x) : ℕ)) : ℝ≥0∞)
      ∂(Measure.pi fun _ : Fin (((m + 1) + 1) + 1) => geometricMeasure p)
    = V + ∫⁻ y : Fin ((m + 1) + 1) → ℕ, (((S (List.ofFn y) : ℕ)) : ℝ≥0∞)
      ∂(Measure.pi fun _ : Fin ((m + 1) + 1) => geometricMeasure p) := by
  have decomp : ∀ x : Fin (((m + 1) + 1) + 1) → ℕ,
      (((S (List.ofFn x) : ℕ)) : ℝ≥0∞)
        = (((h (x 0) ((Fin.tail x) 0) ((Fin.tail (Fin.tail x)) 0) : ℕ)) : ℝ≥0∞)
          + (((S (List.ofFn (Fin.tail x)) : ℕ)) : ℝ≥0∞) := by
    intro x
    have e1 := ofFn_tail x
    have e2 := ofFn_tail (Fin.tail x)
    have e3 := ofFn_tail (Fin.tail (Fin.tail x))
    conv_lhs => rw [e1, e2, e3, hS, Nat.cast_add]
    rw [e2, e3]
  have hpt1 : ∀ x : Fin (((m + 1) + 1) + 1) → ℕ,
      (((h (x 0) ((Fin.tail x) 0) ((Fin.tail (Fin.tail x)) 0) : ℕ)) : ℝ≥0∞)
        + (((S (List.ofFn (Fin.tail x)) : ℕ)) : ℝ≥0∞)
      = (fun w : ℕ × (Fin ((m + 1) + 1) → ℕ) =>
          (((h w.1 ((w.2) 0) ((Fin.tail w.2) 0) : ℕ)) : ℝ≥0∞)
            + (((S (List.ofFn w.2) : ℕ)) : ℝ≥0∞))
        ((MeasurableEquiv.piFinSuccAbove _ 0) x) := by
    intro x
    rw [piFinSuccAbove_zero_apply]
  simp_rw [decomp]
  have hfun1 := funext hpt1
  rw [hfun1, ← lintegral_map (f := (fun w : ℕ × (Fin ((m + 1) + 1) → ℕ) =>
      (((h w.1 ((w.2) 0) ((Fin.tail w.2) 0) : ℕ)) : ℝ≥0∞)
        + (((S (List.ofFn w.2) : ℕ)) : ℝ≥0∞))) Measurable.of_discrete
    (MeasurableEquiv.piFinSuccAbove _ 0).measurable,
    (measurePreserving_peel p _).map_eq]
  have hsplit : ∫⁻ w : ℕ × (Fin ((m + 1) + 1) → ℕ),
      (((h w.1 ((w.2) 0) ((Fin.tail w.2) 0) : ℕ)) : ℝ≥0∞)
        + (((S (List.ofFn w.2) : ℕ)) : ℝ≥0∞)
      ∂((geometricMeasure p).prod
        (Measure.pi fun _ : Fin ((m + 1) + 1) => geometricMeasure p))
      = (∫⁻ w : ℕ × (Fin ((m + 1) + 1) → ℕ),
          (((h w.1 ((w.2) 0) ((Fin.tail w.2) 0) : ℕ)) : ℝ≥0∞)
          ∂((geometricMeasure p).prod
            (Measure.pi fun _ : Fin ((m + 1) + 1) => geometricMeasure p)))
        + ∫⁻ w : ℕ × (Fin ((m + 1) + 1) → ℕ),
          (((S (List.ofFn w.2) : ℕ)) : ℝ≥0∞)
          ∂((geometricMeasure p).prod
            (Measure.pi fun _ : Fin ((m + 1) + 1) => geometricMeasure p)) :=
    lintegral_add_left Measurable.of_discrete _
  rw [hsplit]
  congr 1
  · -- Head part: peel the second coordinate and apply `Hval`.
    have hpt2 : ∀ y' : Fin ((m + 1) + 1) → ℕ,
        (∫⁻ a, (((h a ((y') 0) ((Fin.tail y') 0) : ℕ)) : ℝ≥0∞)
          ∂(geometricMeasure p))
        = (fun w : ℕ × (Fin (m + 1) → ℕ) =>
            ∫⁻ a, (((h a w.1 ((w.2) 0) : ℕ)) : ℝ≥0∞) ∂(geometricMeasure p))
          ((MeasurableEquiv.piFinSuccAbove _ 0) y') := by
      intro y'
      rw [piFinSuccAbove_zero_apply]
    have hfibH : ∫⁻ w : ℕ × (Fin ((m + 1) + 1) → ℕ),
        (((h w.1 ((w.2) 0) ((Fin.tail w.2) 0) : ℕ)) : ℝ≥0∞)
        ∂((geometricMeasure p).prod
          (Measure.pi fun _ : Fin ((m + 1) + 1) => geometricMeasure p))
        = ∫⁻ y' : Fin ((m + 1) + 1) → ℕ, ∫⁻ a,
          (((h a ((y') 0) ((Fin.tail y') 0) : ℕ)) : ℝ≥0∞) ∂(geometricMeasure p)
          ∂(Measure.pi fun _ : Fin ((m + 1) + 1) => geometricMeasure p) :=
      lintegral_prod_symm _ Measurable.of_discrete.aemeasurable
    rw [hfibH]
    have hfun2 := funext hpt2
    rw [hfun2, ← lintegral_map (f := (fun w : ℕ × (Fin (m + 1) → ℕ) =>
        ∫⁻ a, (((h a w.1 ((w.2) 0) : ℕ)) : ℝ≥0∞) ∂(geometricMeasure p)))
      Measurable.of_discrete
      (MeasurableEquiv.piFinSuccAbove _ 0).measurable,
      (measurePreserving_peel p _).map_eq]
    have hfibH2 : ∫⁻ w : ℕ × (Fin (m + 1) → ℕ),
        (∫⁻ a, (((h a w.1 ((w.2) 0) : ℕ)) : ℝ≥0∞) ∂(geometricMeasure p))
        ∂((geometricMeasure p).prod
          (Measure.pi fun _ : Fin (m + 1) => geometricMeasure p))
        = ∫⁻ y : Fin (m + 1) → ℕ, ∫⁻ b, ∫⁻ a,
          (((h a b (y 0) : ℕ)) : ℝ≥0∞) ∂(geometricMeasure p)
          ∂(geometricMeasure p)
          ∂(Measure.pi fun _ : Fin (m + 1) => geometricMeasure p) :=
      lintegral_prod_symm _ Measurable.of_discrete.aemeasurable
    rw [hfibH2]
    exact Hval m
  · -- Tail part: independent of the first coordinate.
    have hfibK : ∫⁻ w : ℕ × (Fin ((m + 1) + 1) → ℕ),
        (((S (List.ofFn w.2) : ℕ)) : ℝ≥0∞)
        ∂((geometricMeasure p).prod
          (Measure.pi fun _ : Fin ((m + 1) + 1) => geometricMeasure p))
        = ∫⁻ a : ℕ, ∫⁻ y' : Fin ((m + 1) + 1) → ℕ,
          (((S (List.ofFn y') : ℕ)) : ℝ≥0∞)
          ∂(Measure.pi fun _ : Fin ((m + 1) + 1) => geometricMeasure p)
          ∂(geometricMeasure p) :=
      lintegral_prod _ Measurable.of_discrete.aemeasurable
    rw [hfibK]
    rw [lintegral_const]
    simp

/-- Positivity of the success probability. -/
private lemma unitInterval_pos {p : unitInterval} (hp0 : p ≠ 0) : 0 < (p : ℝ) :=
  Subtype.coe_lt_coe.mpr (unitInterval.pos_iff_ne_zero.mpr hp0)

/-- The success probability is below one. -/
private lemma unitInterval_lt_one {p : unitInterval} (hp1 : p ≠ 1) : (p : ℝ) < 1 :=
  Subtype.coe_lt_coe.mpr (unitInterval.lt_one_iff_ne_one.mpr hp1)

/-- Marginal at coordinate zero. -/
private lemma lintegral_marginal_zero (p : unitInterval) (m : ℕ) (F : ℕ → ℝ≥0∞) :
    ∫⁻ y : Fin (m + 1) → ℕ, F (y 0)
      ∂(Measure.pi fun _ : Fin (m + 1) => geometricMeasure p)
    = ∫⁻ t, F t ∂(geometricMeasure p) := by
  have hfun : (fun y : Fin (m + 1) → ℕ => F (y 0))
      = (fun y => F ((Function.eval 0) y)) := rfl
  rw [hfun, (measurePreserving_eval
    (fun _ : Fin (m + 1) => geometricMeasure p) 0).lintegral_comp (f := F)
    Measurable.of_discrete]

/-- Inner integral over a geometric variable of a single-point mass. -/
private lemma lintegral_geometric_single (p : unitInterval) (hp0 : p ≠ 0)
    (c : ℕ) (K : ℕ → ℝ≥0∞) :
    ∫⁻ a, (if a = c then K a else 0) ∂(geometricMeasure p)
      = ENNReal.ofReal ((1 - (p : ℝ)) ^ c * (p : ℝ)) * K c := by
  rw [lintegral_geometricMeasure p hp0]
  have hpt : ∀ a : ℕ, ENNReal.ofReal ((1 - (p : ℝ)) ^ a * (p : ℝ))
      * (if a = c then K a else 0)
      = (if a = c then ENNReal.ofReal ((1 - (p : ℝ)) ^ a * (p : ℝ)) * K a
        else 0) := by
    intro a
    by_cases ha : a = c <;> simp [ha]
  simp_rw [hpt, tsum_ite_eq]

/-- Inner integral when the mass sits on `a = c ∧ P a`. -/
private lemma lintegral_geometric_and_eq (p : unitInterval) (hp0 : p ≠ 0)
    (c : ℕ) (P : ℕ → Prop) [DecidablePred P] (X : ℕ → ℝ≥0∞) :
    ∫⁻ a, (if a = c ∧ P a then X a else 0) ∂(geometricMeasure p)
      = ENNReal.ofReal ((1 - (p : ℝ)) ^ c * (p : ℝ))
        * (if P c then X c else 0) := by
  have hpt : ∀ a : ℕ, (if a = c ∧ P a then X a else 0)
      = (if a = c then (if P a then X a else 0) else 0) := by
    intro a
    by_cases ha : a = c <;> simp [ha]
  simp_rw [hpt]
  rw [lintegral_geometric_single p hp0]

/-- Tail of a tsum over `ℕ`, reindexed. -/
private lemma tsum_Ioi_eq (F : ℕ → ℝ≥0∞) (d : ℕ) :
    ∑' b, (if d ≤ b then F b else 0) = ∑' k, F (d + k) := by
  have hsup : Function.support (fun b => if d ≤ b then F b else 0) ⊆ {b | d ≤ b} := by
    intro b hb
    by_cases hle : d ≤ b
    · exact hle
    · have hb' : (if d ≤ b then F b else 0) ≠ 0 := hb
      simp [hle] at hb'
  have hsub : ∑' b, (if d ≤ b then F b else 0)
      = ∑' x : {b // d ≤ b}, F x := by
    rw [← tsum_subtype_eq_of_support_subset (s := {b | d ≤ b}) hsup]
    apply tsum_congr
    rintro ⟨b, hb⟩
    have hb' : d ≤ b := hb
    exact ite_eq_left hb'
  rw [hsub]
  let e : ℕ ≃ {b // d ≤ b} :=
    { toFun := fun k => ⟨d + k, Nat.le_add_right d k⟩
      invFun := fun x => x.1 - d
      left_inv := fun k => by simp
      right_inv := fun x => by
        obtain ⟨b, hb⟩ := x
        simp only []
        congr 1
        omega }
  rw [← Equiv.tsum_eq e (fun x : {b // d ≤ b} => F (x : ℕ))]
  apply tsum_congr
  intro k
  rfl

/-- The weighted geometric series in `ℝ≥0∞`. -/
private lemma tsum_natCast_succ_mul_pow (r : ℝ≥0∞) :
    ∑' k : ℕ, (((k + 1 : ℕ)) : ℝ≥0∞) * r ^ k = (1 - r)⁻¹ ^ 2 := by
  have h1 : ∀ k : ℕ, (((k + 1 : ℕ)) : ℝ≥0∞) * r ^ k
      = ∑' j, (if j ≤ k then r ^ k else 0) := by
    intro k
    rw [tsum_eq_sum (s := Finset.range (k + 1))
      (f := fun j => if j ≤ k then r ^ k else 0)
      (fun j hj => ite_eq_right (by simp only [Finset.mem_range, not_lt] at hj; omega))]
    have hsum : ∑ j ∈ Finset.range (k + 1), (if j ≤ k then r ^ k else 0)
        = ∑ j ∈ Finset.range (k + 1), r ^ k :=
      Finset.sum_congr rfl
        (fun j hj => ite_eq_left (by simp only [Finset.mem_range] at hj; omega))
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp_rw [h1]
  rw [tsum_comm]
  simp_rw [tsum_Ioi_eq]
  simp_rw [pow_add]
  simp_rw [ENNReal.tsum_mul_left]
  simp_rw [ENNReal.tsum_geometric]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, pow_two]

/-- Tail of a tsum over `ℕ`, strict form. -/
private lemma tsum_Ioi_eq' (F : ℕ → ℝ≥0∞) (c : ℕ) :
    ∑' b, (if c < b then F b else 0) = ∑' k, F (c + 1 + k) := by
  have hcond : ∀ b : ℕ, (if c < b then F b else 0)
      = (if c + 1 ≤ b then F b else 0) := by
    intro b
    by_cases hb : c < b
    · have h1 : c + 1 ≤ b := Nat.succ_le_iff.mpr hb
      rw [ite_eq_left hb, ite_eq_left h1]
    · have h2 : ¬ c + 1 ≤ b := fun h => hb (Nat.succ_le_iff.mp h)
      rw [ite_eq_right hb, ite_eq_right h2]
  simp_rw [hcond]
  simp_rw [tsum_Ioi_eq]

/-- Base case: the statistic vanishes on words of length two. -/
private lemma lintegral_stat_base (p : unitInterval) (S : List ℕ → ℕ)
    (h2 : ∀ a b, S [a, b] = 0) :
    ∫⁻ x : Fin 2 → ℕ, (((S (List.ofFn x) : ℕ)) : ℝ≥0∞)
      ∂(Measure.pi fun _ : Fin 2 => geometricMeasure p) = 0 := by
  have h0 : ∀ x : Fin 2 → ℕ, (((S (List.ofFn x) : ℕ)) : ℝ≥0∞) = 0 := by
    intro x
    have e1 := ofFn_tail x
    have e2 := ofFn_tail (Fin.tail x)
    have e3 := List.ofFn_zero (f := Fin.tail (Fin.tail x))
    simp only [e1, e2, e3, h2, Nat.cast_zero]
  simp_rw [h0]
  simp [lintegral_const]

/-- For independent geometric variables on the naturals with success probability $0 < p \le 1$,
the expected weight $f(a,b)$ on triples $(a,b,a)$ satisfying a decidable condition $P(a,b)$,
zero elsewhere, is a double sum over the endpoint and center. Here $f$ is natural-valued and
the last endpoint is the first coordinate of a word of length $m+1$ for natural $m$. -/
private lemma lintegral_geometric_equal_endpoints (p : unitInterval) (hp0 : p ≠ 0) (m : ℕ)
    (P : ℕ → ℕ → Prop) [inst : DecidableRel P] (f : ℕ → ℕ → ℕ) :
    let w (t : ℕ) := ENNReal.ofReal (1 - (p : ℝ)) ^ t * ENNReal.ofReal (p : ℝ)
    ∫⁻ y : Fin (m + 1) → ℕ, ∫⁻ b, ∫⁻ a,
      ((if a = y 0 ∧ P a b then f a b else 0 : ℕ) : ℝ≥0∞)
      ∂(geometricMeasure p) ∂(geometricMeasure p)
      ∂(Measure.pi fun _ : Fin (m + 1) => geometricMeasure p)
    = ∑' t, w t * ∑' b, if P t b then (f t b : ℝ≥0∞) * w b * w t else 0 := by
  intro w
  have hq : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hw (t : ℕ) : ENNReal.ofReal ((1 - (p : ℝ)) ^ t * (p : ℝ)) = w t := by
    rw [ENNReal.ofReal_mul (pow_nonneg hq t), ENNReal.ofReal_pow hq]
  simp only [Nat.cast_ite, Nat.cast_zero]
  rw [lintegral_marginal_zero p m (fun t => ∫⁻ b, ∫⁻ a,
    (if a = t ∧ P a b then (f a b : ℝ≥0∞) else 0) ∂(geometricMeasure p) ∂(geometricMeasure p)),
    lintegral_geometricMeasure p hp0]
  refine tsum_congr fun t => ?_
  rw [hw, lintegral_geometricMeasure p hp0]
  congr 1
  refine tsum_congr fun b => ?_
  rw [lintegral_geometric_and_eq p hp0 t (fun a => P a b) (fun a => f a b), hw, hw]
  by_cases h : P t b
  · simp only [ite_eq_left h]
    ring
  · simp only [ite_eq_right h, mul_zero]

/-- For $p,q \in [0,\infty]$ and $f : \mathbb{N} \to [0,\infty]$, sum over centers above a
fixed natural endpoint $t$ by indexing the height as $k+1$. -/
private lemma tsum_peak_tail (p q : ℝ≥0∞) (f : ℕ → ℝ≥0∞) (t : ℕ) :
    (∑' b, if t < b then f (b - t) * (q ^ b * p) * (q ^ t * p) else 0) =
      (q ^ t * p) * (q ^ (t + 1) * (p * ∑' k : ℕ, f (k + 1) * q ^ k)) := by
  rw [tsum_Ioi_eq', ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [show t + 1 + k - t = k + 1 by omega, pow_add q (t + 1)]
  ring

/-- Sum over the common endpoint of a peak with middle-coordinate tail `q ^ (t + 1) * c`. -/
private lemma tsum_peak_weights (p q c : ℝ≥0∞) :
    (∑' t : ℕ, (q ^ t * p) * ((q ^ t * p) * (q ^ (t + 1) * c))) =
      p ^ 2 * q * c * (1 - q ^ 3)⁻¹ := by
  rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun t => ?_
  rw [pow_succ q t, pow_right_comm q 3 t]
  ring

/-- Sum valleys by their center `b`, pairing the equal endpoint weights at `t > b`. -/
private lemma tsum_valley_by_center (w f : ℕ → ℝ≥0∞) :
    (∑' t, w t * ∑' b, if b < t then f (t - b) * w b * w t else 0) =
      ∑' b, w b * ∑' t, if b < t then f (t - b) * w t ^ 2 else 0 := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun b => tsum_congr fun t => ?_
  by_cases h : b < t
  · simp only [ite_eq_left h]
    ring
  · simp only [ite_eq_right h, mul_zero]

/-- For a fixed valley center, factor out the squared mass at the first possible endpoint. -/
private lemma tsum_valley_tail (p q : ℝ≥0∞) (f : ℕ → ℝ≥0∞) (b : ℕ) :
    (∑' t, if b < t then f (t - b) * (q ^ t * p) ^ 2 else 0) =
      (q ^ (b + 1) * p) ^ 2 * ∑' k : ℕ, f (k + 1) * (q ^ 2) ^ k := by
  rw [tsum_Ioi_eq', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [show b + 1 + k - b = k + 1 by omega, pow_add q (b + 1), pow_right_comm q 2 k]
  ring

/-- Sum over valley centers after factoring out the depth series `c`. -/
private lemma tsum_valley_weights (p q c : ℝ≥0∞) :
    (∑' b : ℕ, (q ^ b * p) * ((q ^ (b + 1) * p) ^ 2 * c)) =
      p ^ 3 * q ^ 2 * c * (1 - q ^ 3)⁻¹ := by
  rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  rw [pow_succ q b, pow_right_comm q 3 b]
  ring

/-- For a nonnegative real $q$ and natural $n$, converting $1-q^n$ to a nonnegative extended
real commutes with taking the power and truncated subtraction from one. -/
private lemma one_sub_ofReal_pow {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    1 - ENNReal.ofReal q ^ n = ENNReal.ofReal (1 - q ^ n) := by
  rw [ENNReal.ofReal_sub _ (pow_nonneg hq n), ENNReal.ofReal_one, ENNReal.ofReal_pow hq]

/-- For $p$ in the unit interval, the complement of $1-p$ in the nonnegative extended reals
is the image of $p$. -/
private lemma one_sub_ofReal_compl (p : unitInterval) :
    1 - ENNReal.ofReal (1 - (p : ℝ)) = ENNReal.ofReal (p : ℝ) := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr p.2.2), sub_sub_cancel]

/-- Head evaluation for the symmetric peak count. -/
private lemma Hval_peakCount (p : unitInterval) (hp0 : p ≠ 0) (hp1 : p ≠ 1) (m : ℕ) :
    ∫⁻ y : Fin (m + 1) → ℕ, ∫⁻ b, ∫⁻ a,
      (((if a = y 0 ∧ a < b then (1 : ℕ) else 0 : ℕ)) : ℝ≥0∞)
      ∂(geometricMeasure p) ∂(geometricMeasure p)
      ∂(Measure.pi fun _ : Fin (m + 1) => geometricMeasure p)
    = ENNReal.ofReal ((p : ℝ) ^ 2 * (1 - (p : ℝ)) / (1 - (1 - (p : ℝ)) ^ 3)) := by
  have hp_pos : 0 < (p : ℝ) := unitInterval_pos hp0
  have hp_lt1 : (p : ℝ) < 1 := unitInterval_lt_one hp1
  have hp_nn : 0 ≤ (p : ℝ) := hp_pos.le
  have hq_nn : 0 ≤ 1 - (p : ℝ) := by linarith
  have hq_lt1 : 1 - (p : ℝ) < 1 := by linarith
  have hP0 : ENNReal.ofReal (p : ℝ) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le.mpr hp_pos
  rw [lintegral_geometric_equal_endpoints p hp0 m (fun a b => a < b) (fun _ _ => 1)]
  simp only [Nat.cast_one]
  simp_rw [tsum_peak_tail _ _ (fun _ => 1), one_mul, ENNReal.tsum_geometric]
  rw [tsum_peak_weights, one_sub_ofReal_compl p, ENNReal.mul_inv_cancel hP0 ENNReal.ofReal_ne_top,
    mul_one]
  have hq3_lt1 : (1 - (p : ℝ)) ^ 3 < 1 := pow_lt_one₀ hq_nn hq_lt1 three_ne_zero
  have hY : ENNReal.ofReal ((p : ℝ) ^ 2 * (1 - (p : ℝ)) / (1 - (1 - (p : ℝ)) ^ 3))
      = (ENNReal.ofReal (p : ℝ) ^ 2 * ENNReal.ofReal (1 - (p : ℝ)))
        / ENNReal.ofReal (1 - (1 - (p : ℝ)) ^ 3) := by
    rw [ENNReal.ofReal_div_of_pos (by linarith [hq3_lt1])]
    congr 1
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hp_nn]
  rw [hY, one_sub_ofReal_pow hq_nn, div_eq_mul_inv]

/-- Head evaluation for the symmetric valley count. -/
private lemma Hval_valleyCount (p : unitInterval) (hp0 : p ≠ 0) (hp1 : p ≠ 1) (m : ℕ) :
    ∫⁻ y : Fin (m + 1) → ℕ, ∫⁻ b, ∫⁻ a,
      (((if a = y 0 ∧ b < a then (1 : ℕ) else 0 : ℕ)) : ℝ≥0∞)
      ∂(geometricMeasure p) ∂(geometricMeasure p)
      ∂(Measure.pi fun _ : Fin (m + 1) => geometricMeasure p)
    = ENNReal.ofReal (((p : ℝ) ^ 3 * (1 - (p : ℝ)) ^ 2 / (1 - (1 - (p : ℝ)) ^ 2))
      / (1 - (1 - (p : ℝ)) ^ 3)) := by
  have hp_pos : 0 < (p : ℝ) := unitInterval_pos hp0
  have hp_lt1 : (p : ℝ) < 1 := unitInterval_lt_one hp1
  have hp_nn : 0 ≤ (p : ℝ) := hp_pos.le
  have hq_nn : 0 ≤ 1 - (p : ℝ) := by linarith
  have hq_lt1 : 1 - (p : ℝ) < 1 := by linarith
  rw [lintegral_geometric_equal_endpoints p hp0 m (fun a b => b < a) (fun _ _ => 1)]
  simp only [Nat.cast_one]
  rw [tsum_valley_by_center _ (fun _ => 1)]
  simp_rw [tsum_valley_tail _ _ (fun _ => 1), one_mul, ENNReal.tsum_geometric]
  rw [tsum_valley_weights]
  have hq2_lt1 : (1 - (p : ℝ)) ^ 2 < 1 := pow_lt_one₀ hq_nn hq_lt1 two_ne_zero
  have hq3_lt1 : (1 - (p : ℝ)) ^ 3 < 1 := pow_lt_one₀ hq_nn hq_lt1 three_ne_zero
  have hY : ENNReal.ofReal (((p : ℝ) ^ 3 * (1 - (p : ℝ)) ^ 2 / (1 - (1 - (p : ℝ)) ^ 2))
        / (1 - (1 - (p : ℝ)) ^ 3))
      = ((ENNReal.ofReal (p : ℝ) ^ 3 * ENNReal.ofReal (1 - (p : ℝ)) ^ 2)
        * (ENNReal.ofReal (1 - (1 - (p : ℝ)) ^ 2))⁻¹)
        * (ENNReal.ofReal (1 - (1 - (p : ℝ)) ^ 3))⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by linarith [hq3_lt1]),
      ENNReal.ofReal_div_of_pos (by linarith [hq2_lt1]),
      div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.ofReal_mul (pow_nonneg hp_nn 3),
      ENNReal.ofReal_pow hp_nn, ENNReal.ofReal_pow hq_nn]
  rw [hY, one_sub_ofReal_pow hq_nn 2, one_sub_ofReal_pow hq_nn 3]

/-- Head evaluation for the symmetric peak height sum. -/
private lemma Hval_peakHeight (p : unitInterval) (hp0 : p ≠ 0) (hp1 : p ≠ 1) (m : ℕ) :
    ∫⁻ y : Fin (m + 1) → ℕ, ∫⁻ b, ∫⁻ a,
      (((if a = y 0 ∧ a < b then b - a else 0 : ℕ)) : ℝ≥0∞)
      ∂(geometricMeasure p) ∂(geometricMeasure p)
      ∂(Measure.pi fun _ : Fin (m + 1) => geometricMeasure p)
    = ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)) / (1 - (1 - (p : ℝ)) ^ 3)) := by
  have hp_pos : 0 < (p : ℝ) := unitInterval_pos hp0
  have hp_lt1 : (p : ℝ) < 1 := unitInterval_lt_one hp1
  have hp_nn : 0 ≤ (p : ℝ) := hp_pos.le
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hq_nn : 0 ≤ 1 - (p : ℝ) := by linarith
  have hq_lt1 : 1 - (p : ℝ) < 1 := by linarith
  have hq3_lt1 : (1 - (p : ℝ)) ^ 3 < 1 := pow_lt_one₀ hq_nn hq_lt1 three_ne_zero
  have hD3_ne : (1 - (1 - (p : ℝ)) ^ 3) ≠ 0 := by linarith [hq3_lt1]
  rw [lintegral_geometric_equal_endpoints p hp0 m (fun a b => a < b) (fun a b => b - a)]
  simp_rw [tsum_peak_tail _ _ (fun k => k), tsum_natCast_succ_mul_pow]
  rw [tsum_peak_weights, one_sub_ofReal_compl p, one_sub_ofReal_pow hq_nn 3]
  rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos (by linarith),
    ← ENNReal.ofReal_pow hp_nn, ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- Head evaluation for the symmetric valley depth sum. -/
private lemma Hval_valleyDepth (p : unitInterval) (hp0 : p ≠ 0) (hp1 : p ≠ 1) (m : ℕ) :
    ∫⁻ y : Fin (m + 1) → ℕ, ∫⁻ b, ∫⁻ a,
      (((if a = y 0 ∧ b < a then a - b else 0 : ℕ)) : ℝ≥0∞)
      ∂(geometricMeasure p) ∂(geometricMeasure p)
      ∂(Measure.pi fun _ : Fin (m + 1) => geometricMeasure p)
    = ENNReal.ofReal ((1 - (p : ℝ)) * ((p : ℝ) / (1 - (1 - (p : ℝ)) ^ 3)
      - 1 / (1 + (1 - (p : ℝ))) ^ 2)) := by
  have hp_pos : 0 < (p : ℝ) := unitInterval_pos hp0
  have hp_lt1 : (p : ℝ) < 1 := unitInterval_lt_one hp1
  have hp_nn : 0 ≤ (p : ℝ) := hp_pos.le
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hq_nn : 0 ≤ 1 - (p : ℝ) := by linarith
  have hq_lt1 : 1 - (p : ℝ) < 1 := by linarith
  have hq2_lt1 : (1 - (p : ℝ)) ^ 2 < 1 := pow_lt_one₀ hq_nn hq_lt1 two_ne_zero
  have hq3_lt1 : (1 - (p : ℝ)) ^ 3 < 1 := pow_lt_one₀ hq_nn hq_lt1 three_ne_zero
  have hD2_ne : (1 - (1 - (p : ℝ)) ^ 2) ≠ 0 := by linarith [hq2_lt1]
  have hD3_ne : (1 - (1 - (p : ℝ)) ^ 3) ≠ 0 := by linarith [hq3_lt1]
  have h1q_ne : (1 : ℝ) + (1 - (p : ℝ)) ≠ 0 := ne_of_gt (by linarith)
  rw [lintegral_geometric_equal_endpoints p hp0 m (fun a b => b < a) (fun a b => a - b)]
  rw [tsum_valley_by_center _ (fun k => k)]
  simp_rw [tsum_valley_tail _ _ (fun k => k), tsum_natCast_succ_mul_pow]
  rw [tsum_valley_weights]
  rw [one_sub_ofReal_pow hq_nn 2, one_sub_ofReal_pow hq_nn 3]
  rw [← ENNReal.ofReal_inv_of_pos (by linarith [hq2_lt1]),
    ← ENNReal.ofReal_inv_of_pos (by linarith [hq3_lt1]),
    ← ENNReal.ofReal_pow hp_nn, ← ENNReal.ofReal_pow hq_nn,
    ← ENNReal.ofReal_pow (inv_nonneg.mpr (by linarith [hq2_lt1])),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

/-- Closed form for a list statistic satisfying the recurrence. -/
private lemma lintegral_stat_closed (p : unitInterval) (S : List ℕ → ℕ)
    (h : ℕ → ℕ → ℕ → ℕ)
    (hS : ∀ a b c t, S (a :: b :: c :: t) = h a b c + S (b :: c :: t))
    (V : ℝ≥0∞)
    (Hval : ∀ m, ∫⁻ y : Fin (m + 1) → ℕ, ∫⁻ b, ∫⁻ a,
      (((h a b (y 0) : ℕ)) : ℝ≥0∞) ∂(geometricMeasure p) ∂(geometricMeasure p)
        ∂(Measure.pi fun _ : Fin (m + 1) => geometricMeasure p) = V)
    (h2 : ∀ a b, S [a, b] = 0) (n : ℕ) (hn : 2 ≤ n) :
    ∫⁻ x : Fin n → ℕ, (((S (List.ofFn x) : ℕ)) : ℝ≥0∞)
      ∂(Measure.pi fun _ : Fin n => geometricMeasure p)
    = ((n - 2 : ℕ) : ℝ≥0∞) * V := by
  have h0 : (∫⁻ x : Fin 2 → ℕ, (((S (List.ofFn x) : ℕ)) : ℝ≥0∞)
      ∂(Measure.pi fun _ : Fin 2 => geometricMeasure p)) = 0 :=
    lintegral_stat_base p S h2
  have hR : ∀ m, (∫⁻ x : Fin (((m + 1) + 1) + 1) → ℕ,
        (((S (List.ofFn x) : ℕ)) : ℝ≥0∞)
        ∂(Measure.pi fun _ : Fin (((m + 1) + 1) + 1) => geometricMeasure p))
      = V + (∫⁻ y : Fin ((m + 1) + 1) → ℕ, (((S (List.ofFn y) : ℕ)) : ℝ≥0∞)
        ∂(Measure.pi fun _ : Fin ((m + 1) + 1) => geometricMeasure p)) :=
    fun m => lintegral_stat_recurrence p S h hS V Hval m
  have hmain := lintegral_stat_of_recurrence
    (fun n => ∫⁻ x : Fin n → ℕ, (((S (List.ofFn x) : ℕ)) : ℝ≥0∞)
      ∂(Measure.pi fun _ : Fin n => geometricMeasure p)) V h0 hR (n - 2)
  have hmain2 : (∫⁻ x : Fin ((n - 2) + 2) → ℕ, (((S (List.ofFn x) : ℕ)) : ℝ≥0∞)
      ∂(Measure.pi fun _ : Fin ((n - 2) + 2) => geometricMeasure p))
      = ((n - 2 : ℕ) : ℝ≥0∞) * V := hmain
  rw [Nat.sub_add_cancel hn] at hmain2
  exact hmain2

/-- From the lintegral closed form to the integral. -/
private lemma integral_stat_of_lintegral (n : ℕ) (p : unitInterval)
    (S : List ℕ → ℕ) (Y : ℝ) (hYnn : 0 ≤ Y)
    (hL : ∫⁻ x : Fin n → ℕ, (((S (List.ofFn x) : ℕ)) : ℝ≥0∞)
      ∂(Measure.pi fun _ : Fin n => geometricMeasure p)
      = ((n - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal Y) :
    ∫ x : Fin n → ℕ, (((S (List.ofFn x) : ℕ)) : ℝ)
      ∂(Measure.pi fun _ : Fin n => geometricMeasure p)
    = Y * (((n - 2 : ℕ)) : ℝ) := by
  have hnn : 0 ≤ᵐ[Measure.pi fun _ : Fin n => geometricMeasure p]
      (fun x : Fin n → ℕ => (((S (List.ofFn x) : ℕ)) : ℝ)) :=
    Filter.Eventually.of_forall (fun x => Nat.cast_nonneg _)
  have hmeas : AEStronglyMeasurable
      (fun x : Fin n → ℕ => (((S (List.ofFn x) : ℕ)) : ℝ))
      (Measure.pi fun _ : Fin n => geometricMeasure p) :=
    Measurable.of_discrete.aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  have hofReal : ∀ x : Fin n → ℕ,
      ENNReal.ofReal ((((S (List.ofFn x) : ℕ)) : ℝ))
      = (((S (List.ofFn x) : ℕ)) : ℝ≥0∞) :=
    fun x => ENNReal.ofReal_natCast _
  simp_rw [hofReal, hL]
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hYnn]
  ring

/-- Expected number of symmetric peaks in a geometric word. -/
private lemma integral_peakCount (n : ℕ) (hn : 2 ≤ n) (p : unitInterval) (hp0 : p ≠ 0)
    (hp1 : p ≠ 1) :
    ∫ x : Fin n → ℕ, (((symmetricPeakCount (List.ofFn x) : ℕ)) : ℝ)
      ∂(Measure.pi fun _ : Fin n => geometricMeasure p)
    = ((p : ℝ) ^ 2 * (1 - (p : ℝ)) / (1 - (1 - (p : ℝ)) ^ 3))
      * (((n - 2 : ℕ)) : ℝ) := by
  have hS : ∀ a b c t, symmetricPeakCount (a :: b :: c :: t)
      = (if a = c ∧ a < b then 1 else 0) + symmetricPeakCount (b :: c :: t) :=
    fun a b c t => rfl
  have h2 : ∀ a b, symmetricPeakCount [a, b] = 0 := fun a b => rfl
  have hL := lintegral_stat_closed p symmetricPeakCount
    (fun a b c => if a = c ∧ a < b then 1 else 0) hS _ (Hval_peakCount p hp0 hp1)
    h2 n hn
  have hYnn : 0 ≤ (p : ℝ) ^ 2 * (1 - (p : ℝ)) / (1 - (1 - (p : ℝ)) ^ 3) := by
    have hp_pos : 0 < (p : ℝ) := unitInterval_pos hp0
    have hp_lt1 : (p : ℝ) < 1 := unitInterval_lt_one hp1
    have hq_nn : 0 ≤ 1 - (p : ℝ) := by linarith
    have hD3_nn : 0 ≤ 1 - (1 - (p : ℝ)) ^ 3 := by
      have hq_lt1 : 1 - (p : ℝ) < 1 := by linarith
      have h := pow_lt_one₀ hq_nn hq_lt1 three_ne_zero
      linarith
    exact div_nonneg (mul_nonneg (sq_nonneg _) hq_nn) hD3_nn
  exact integral_stat_of_lintegral n p symmetricPeakCount _ hYnn hL

/-- Expected number of symmetric valleys in a geometric word. -/
private lemma integral_valleyCount (n : ℕ) (hn : 2 ≤ n) (p : unitInterval) (hp0 : p ≠ 0)
    (hp1 : p ≠ 1) :
    ∫ x : Fin n → ℕ, (((symmetricValleyCount (List.ofFn x) : ℕ)) : ℝ)
      ∂(Measure.pi fun _ : Fin n => geometricMeasure p)
    = (((p : ℝ) ^ 3 * (1 - (p : ℝ)) ^ 2 / (1 - (1 - (p : ℝ)) ^ 2))
      / (1 - (1 - (p : ℝ)) ^ 3)) * (((n - 2 : ℕ)) : ℝ) := by
  have hS : ∀ a b c t, symmetricValleyCount (a :: b :: c :: t)
      = (if a = c ∧ b < a then 1 else 0) + symmetricValleyCount (b :: c :: t) :=
    fun a b c t => rfl
  have h2 : ∀ a b, symmetricValleyCount [a, b] = 0 := fun a b => rfl
  have hL := lintegral_stat_closed p symmetricValleyCount
    (fun a b c => if a = c ∧ b < a then 1 else 0) hS _ (Hval_valleyCount p hp0 hp1)
    h2 n hn
  have hYnn : 0 ≤ ((p : ℝ) ^ 3 * (1 - (p : ℝ)) ^ 2 / (1 - (1 - (p : ℝ)) ^ 2))
      / (1 - (1 - (p : ℝ)) ^ 3) := by
    have hp_pos : 0 < (p : ℝ) := unitInterval_pos hp0
    have hp_lt1 : (p : ℝ) < 1 := unitInterval_lt_one hp1
    have hq_nn : 0 ≤ 1 - (p : ℝ) := by linarith
    have hq_lt1 : 1 - (p : ℝ) < 1 := by linarith
    have hD2_nn : 0 ≤ 1 - (1 - (p : ℝ)) ^ 2 := by
      have h := pow_lt_one₀ hq_nn hq_lt1 two_ne_zero
      linarith
    have hD3_nn : 0 ≤ 1 - (1 - (p : ℝ)) ^ 3 := by
      have h := pow_lt_one₀ hq_nn hq_lt1 three_ne_zero
      linarith
    exact div_nonneg
      (div_nonneg (mul_nonneg (pow_nonneg (unitInterval_pos hp0).le 3)
        (pow_nonneg hq_nn 2)) hD2_nn) hD3_nn
  exact integral_stat_of_lintegral n p symmetricValleyCount _ hYnn hL

/-- Expected symmetric peak height sum in a geometric word. -/
private lemma integral_peakHeight (n : ℕ) (hn : 2 ≤ n) (p : unitInterval) (hp0 : p ≠ 0)
    (hp1 : p ≠ 1) :
    ∫ x : Fin n → ℕ, (((symmetricPeakHeightSum (List.ofFn x) : ℕ)) : ℝ)
      ∂(Measure.pi fun _ : Fin n => geometricMeasure p)
    = ((p : ℝ) * (1 - (p : ℝ)) / (1 - (1 - (p : ℝ)) ^ 3)) * (((n - 2 : ℕ)) : ℝ) := by
  have hS : ∀ a b c t, symmetricPeakHeightSum (a :: b :: c :: t)
      = (if a = c ∧ a < b then b - a else 0)
        + symmetricPeakHeightSum (b :: c :: t) := by
    intro a b c t
    rfl
  have h2 : ∀ a b, symmetricPeakHeightSum [a, b] = 0 := fun a b => rfl
  have hL := lintegral_stat_closed p symmetricPeakHeightSum
    (fun a b c => if a = c ∧ a < b then b - a else 0) hS _
    (Hval_peakHeight p hp0 hp1) h2 n hn
  have hYnn : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) / (1 - (1 - (p : ℝ)) ^ 3) := by
    have hp_pos : 0 < (p : ℝ) := unitInterval_pos hp0
    have hp_lt1 : (p : ℝ) < 1 := unitInterval_lt_one hp1
    have hq_nn : 0 ≤ 1 - (p : ℝ) := by linarith
    have hD3_nn : 0 ≤ 1 - (1 - (p : ℝ)) ^ 3 := by
      have hq_lt1 : 1 - (p : ℝ) < 1 := by linarith
      have h := pow_lt_one₀ hq_nn hq_lt1 three_ne_zero
      linarith
    exact div_nonneg (mul_nonneg (unitInterval_pos hp0).le hq_nn) hD3_nn
  exact integral_stat_of_lintegral n p symmetricPeakHeightSum _ hYnn hL

/-- Expected symmetric valley depth sum in a geometric word. -/
private lemma integral_valleyDepth (n : ℕ) (hn : 2 ≤ n) (p : unitInterval) (hp0 : p ≠ 0)
    (hp1 : p ≠ 1) :
    ∫ x : Fin n → ℕ, (((symmetricValleyDepthSum (List.ofFn x) : ℕ)) : ℝ)
      ∂(Measure.pi fun _ : Fin n => geometricMeasure p)
    = ((1 - (p : ℝ)) * ((p : ℝ) / (1 - (1 - (p : ℝ)) ^ 3)
      - 1 / (1 + (1 - (p : ℝ))) ^ 2)) * (((n - 2 : ℕ)) : ℝ) := by
  have hS : ∀ a b c t, symmetricValleyDepthSum (a :: b :: c :: t)
      = (if a = c ∧ b < a then a - b else 0)
        + symmetricValleyDepthSum (b :: c :: t) := by
    intro a b c t
    rfl
  have h2 : ∀ a b, symmetricValleyDepthSum [a, b] = 0 := fun a b => rfl
  have hL := lintegral_stat_closed p symmetricValleyDepthSum
    (fun a b c => if a = c ∧ b < a then a - b else 0) hS _
    (Hval_valleyDepth p hp0 hp1) h2 n hn
  have hYnn : 0 ≤ (1 - (p : ℝ)) * ((p : ℝ) / (1 - (1 - (p : ℝ)) ^ 3)
      - 1 / (1 + (1 - (p : ℝ))) ^ 2) := by
    have hp_pos : 0 < (p : ℝ) := unitInterval_pos hp0
    have hp_lt1 : (p : ℝ) < 1 := unitInterval_lt_one hp1
    have hq_nn : 0 ≤ 1 - (p : ℝ) := by linarith
    have hq_lt1 : 1 - (p : ℝ) < 1 := by linarith
    have hq3_lt1 : (1 - (p : ℝ)) ^ 3 < 1 := pow_lt_one₀ hq_nn hq_lt1 three_ne_zero
    have hD3_ne : (1 - (1 - (p : ℝ)) ^ 3) ≠ 0 := by linarith [hq3_lt1]
    have h1q_ne : (1 : ℝ) + (1 - (p : ℝ)) ≠ 0 := ne_of_gt (by linarith)
    have hYeq : (1 - (p : ℝ)) * ((p : ℝ) / (1 - (1 - (p : ℝ)) ^ 3)
          - 1 / (1 + (1 - (p : ℝ))) ^ 2)
        = (p : ℝ) * (1 - (p : ℝ)) ^ 2
          / ((1 - (1 - (p : ℝ)) ^ 3) * (1 + (1 - (p : ℝ))) ^ 2) := by
      field_simp
      ring
    rw [hYeq]
    apply div_nonneg (mul_nonneg (unitInterval_pos hp0).le (sq_nonneg _))
    apply mul_nonneg _ (sq_nonneg _)
    linarith [hq3_lt1]
  exact integral_stat_of_lintegral n p symmetricValleyDepthSum _ hYnn hL

@[expose] public section

/-- **Expected symmetric peaks and valleys in geometric words.** Let $n \ge 2$, let
$0 < p < 1$ and $q = 1 - p$, and let $X_1, \dots, X_n$ be independent random variables, each
geometric on $\{0, 1, 2, \dots\}$ with $\Pr(X_i = k) = q^k p$, and consider the word
$X_1 X_2 \cdots X_n$. The expected number of its symmetric peaks is
$p^2 q (n - 2)/(1 - q^3)$, the expected number of its symmetric valleys is
$p^2 \left(\frac{1}{1 - q^2} - \frac{1}{1 - q^3}\right)(n - 2)$, the expected sum of the
heights of its symmetric peaks is $p q (n - 2)/(1 - q^3)$, and the expected sum of the depths
of its symmetric valleys is $q \left(\frac{p}{1 - q^3} - \frac{1}{(1 + q)^2}\right)(n - 2)$.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
Theorem 5 (`integers-2026-A65-thm-5`). -/
theorem integral_symmetricPeakValley_geometric (n : ℕ) (hn : 2 ≤ n)
    (p : unitInterval) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    let q : ℝ := 1 - p
    let μ := Measure.pi fun _ : Fin n => geometricMeasure p
    ∫ x, (symmetricPeakCount (List.ofFn x) : ℝ) ∂μ = p ^ 2 * q / (1 - q ^ 3) * (n - 2) ∧
      ∫ x, (symmetricValleyCount (List.ofFn x) : ℝ) ∂μ =
        p ^ 2 * (1 / (1 - q ^ 2) - 1 / (1 - q ^ 3)) * (n - 2) ∧
      ∫ x, (symmetricPeakHeightSum (List.ofFn x) : ℝ) ∂μ = p * q / (1 - q ^ 3) * (n - 2) ∧
      ∫ x, (symmetricValleyDepthSum (List.ofFn x) : ℝ) ∂μ =
        q * (p / (1 - q ^ 3) - 1 / (1 + q) ^ 2) * (n - 2) := by
  intros
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := integral_peakCount n hn p hp0 hp1
    rw [Nat.cast_sub hn] at h
    simpa only [Nat.cast_ofNat] using h
  · have h := integral_valleyCount n hn p hp0 hp1
    rw [Nat.cast_sub hn] at h
    have hp_pos : 0 < (p : ℝ) := unitInterval_pos hp0
    have hp_lt1 : (p : ℝ) < 1 := unitInterval_lt_one hp1
    have hq_nn : 0 ≤ 1 - (p : ℝ) := by linarith
    have hq_lt1 : 1 - (p : ℝ) < 1 := by linarith
    have hD2_ne : (1 - (1 - (p : ℝ)) ^ 2) ≠ 0 := by
      have h := pow_lt_one₀ hq_nn hq_lt1 two_ne_zero
      linarith
    have hD3_ne : (1 - (1 - (p : ℝ)) ^ 3) ≠ 0 := by
      have h := pow_lt_one₀ hq_nn hq_lt1 three_ne_zero
      linarith
    have hid : (((p : ℝ) ^ 3 * (1 - (p : ℝ)) ^ 2 / (1 - (1 - (p : ℝ)) ^ 2))
        / (1 - (1 - (p : ℝ)) ^ 3))
        = (p : ℝ) ^ 2 * (1 / (1 - (1 - (p : ℝ)) ^ 2) - 1 / (1 - (1 - (p : ℝ)) ^ 3)) := by
      field_simp
      ring
    rw [hid] at h
    simpa only [Nat.cast_ofNat] using h
  · have h := integral_peakHeight n hn p hp0 hp1
    rw [Nat.cast_sub hn] at h
    simpa only [Nat.cast_ofNat] using h
  · have h := integral_valleyDepth n hn p hp0 hp1
    rw [Nat.cast_sub hn] at h
    simpa only [Nat.cast_ofNat] using h

end

end MetaMathlibExt
