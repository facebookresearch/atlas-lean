/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.BinaryRelativeEntropyBinaryRelativeEntropySpec
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import MathlibExt.InformationTheory.BinaryRelativeEntropy

/-!
# Convexity of the binary relative entropy

For success probabilities `p, q ∈ [0, 1]`, the slices `p ↦ d(p, q)` and
`q ↦ d(p, q)` of the binary relative entropy are convex on `[0, 1]` with values
in `(-∞, ∞]`, `d` is nonnegative and vanishes exactly on the diagonal, and each
slice has a unique minimiser.
-/

@[expose] public section

namespace InformationTheory

open scoped ENNReal

private lemma term_ne_bot (a b : ℝ) : binaryRelativeEntropyTerm a b ≠ ⊥ := by
  unfold binaryRelativeEntropyTerm
  split_ifs
  · exact EReal.zero_ne_bot
  · exact bot_lt_top.ne'
  · exact EReal.coe_ne_bot _

private lemma weight_coe_real (r : unitInterval) :
    ((unitInterval.toNNReal r : ℝ≥0∞) : EReal) = ((r : ℝ) : EReal) := by
  rw [← ENNReal.ofReal_coe_nnreal, EReal.coe_ennreal_ofReal,
    max_eq_left (NNReal.coe_nonneg _), unitInterval.coe_toNNReal]

private lemma weight_mul_ne_bot (r : unitInterval) {u : EReal} (hu : u ≠ ⊥) :
    ((unitInterval.toNNReal r : ℝ≥0∞) : EReal) * u ≠ ⊥ := by
  rw [weight_coe_real]
  by_cases h0 : (r : ℝ) = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (r : ℝ) := lt_of_le_of_ne r.2.1 (Ne.symm h0)
    induction u using EReal.rec with
    | bot => exact (hu rfl).elim
    | top =>
      rw [EReal.coe_mul_top_of_pos hpos]
      exact top_ne_bot
    | coe x =>
      rw [← EReal.coe_mul]
      exact EReal.coe_ne_bot _

private lemma weight_mul_add (r : unitInterval) {u v : EReal}
    (hu : u ≠ ⊥) (hv : v ≠ ⊥) :
    ((unitInterval.toNNReal r : ℝ≥0∞) : EReal) * (u + v) =
      ((unitInterval.toNNReal r : ℝ≥0∞) : EReal) * u +
        ((unitInterval.toNNReal r : ℝ≥0∞) : EReal) * v := by
  rw [weight_coe_real]
  by_cases h0 : (r : ℝ) = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (r : ℝ) := lt_of_le_of_ne r.2.1 (Ne.symm h0)
    induction u using EReal.rec with
    | bot => exact (hu rfl).elim
    | top =>
      rw [EReal.top_add_of_ne_bot hv, EReal.coe_mul_top_of_pos hpos,
        EReal.top_add_of_ne_bot]
      rw [← weight_coe_real]
      exact weight_mul_ne_bot r hv
    | coe x =>
      induction v using EReal.rec with
      | bot => exact (hv rfl).elim
      | top =>
        rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot x), EReal.coe_mul_top_of_pos hpos,
          EReal.add_top_of_ne_bot (by rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _)]
      | coe y =>
        simp only [← EReal.coe_add, ← EReal.coe_mul, mul_add]

private lemma binaryRelativeEntropyTerm_convex_right {a x y : ℝ}
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (t : unitInterval) :
    binaryRelativeEntropyTerm a ((1 - (t : ℝ)) * x + (t : ℝ) * y) ≤
      ((unitInterval.toNNReal (unitInterval.symm t) : ℝ≥0∞) : EReal) *
        binaryRelativeEntropyTerm a x +
      ((unitInterval.toNNReal t : ℝ≥0∞) : EReal) *
        binaryRelativeEntropyTerm a y := by
  by_cases ha0 : a = 0
  · subst ha0
    simp [binaryRelativeEntropyTerm]
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    rw [weight_coe_real (unitInterval.symm t), weight_coe_real t, unitInterval.coe_symm_eq]
    by_cases ht0 : (t : ℝ) = 0
    · simp [ht0]
    · by_cases ht1 : (t : ℝ) = 1
      · simp [ht1]
      · have htp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        have h1tp : 0 < 1 - (t : ℝ) := by
          have : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
          linarith
        by_cases hx0 : x = 0
        · subst hx0
          have htx : binaryRelativeEntropyTerm a 0 = ⊤ := by
            simp [binaryRelativeEntropyTerm, ha0]
          rw [htx, EReal.coe_mul_top_of_pos h1tp, EReal.top_add_of_ne_bot]
          · exact le_top
          · rw [← weight_coe_real t]
            exact weight_mul_ne_bot t (term_ne_bot a y)
        · by_cases hy0 : y = 0
          · subst hy0
            have hty : binaryRelativeEntropyTerm a 0 = ⊤ := by
              simp [binaryRelativeEntropyTerm, ha0]
            rw [hty, EReal.coe_mul_top_of_pos htp, EReal.add_top_of_ne_bot]
            · exact le_top
            · rw [← unitInterval.coe_symm_eq, ← weight_coe_real (unitInterval.symm t)]
              exact weight_mul_ne_bot (unitInterval.symm t) (term_ne_bot a x)
          · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
            have hyp : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
            have hmp : 0 < (1 - (t : ℝ)) * x + (t : ℝ) * y := by positivity
            have hconc := strictConcaveOn_log_Ioi.concaveOn.2 hxp hyp h1tp.le htp.le
              (by ring : (1 - (t : ℝ)) + (t : ℝ) = 1)
            simp only [smul_eq_mul] at hconc
            unfold binaryRelativeEntropyTerm
            simp only [ite_eq_right ha0, ite_eq_right hmp.ne', ite_eq_right hx0, ite_eq_right hy0]
            rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
            rw [Real.log_div ha0 hmp.ne', Real.log_div ha0 hx0, Real.log_div ha0 hy0]
            nlinarith

/-- **Convexity of the binary relative entropy.** For success probabilities
`p, q ∈ [0, 1]`, the slices `p ↦ d(p, q)` and `q ↦ d(p, q)` of the binary
relative entropy are convex on `[0, 1]` with values in `(-∞, ∞]`: for
`a, b, λ ∈ [0, 1]`,
`d(λa + (1 - λ)b, q) ≤ λ d(a, q) + (1 - λ) d(b, q)` and
`d(p, λa + (1 - λ)b) ≤ λ d(p, a) + (1 - λ) d(p, b)`, with `0 * ∞ = 0`.
Moreover `d ≥ 0` with equality if and only if `p = q`, so `d(·, q)` is uniquely
minimised at `q` and `d(p, ·)` is uniquely minimised at `p`.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge
University Press, 2020, Lemma 10.2(a), authors' online edition, p. 134
(https://tor-lattimore.com/downloads/book/book.pdf). -/
theorem binaryRelativeEntropy_convex :
    (∀ (x y q t : unitInterval),
      binaryRelativeEntropy (Set.Icc.convexComb x y t) q ≤
        ((unitInterval.toNNReal (unitInterval.symm t) : ℝ≥0∞) : EReal) *
          binaryRelativeEntropy x q +
        ((unitInterval.toNNReal t : ℝ≥0∞) : EReal) * binaryRelativeEntropy y q) ∧
    (∀ (p x y t : unitInterval),
      binaryRelativeEntropy p (Set.Icc.convexComb x y t) ≤
        ((unitInterval.toNNReal (unitInterval.symm t) : ℝ≥0∞) : EReal) *
          binaryRelativeEntropy p x +
        ((unitInterval.toNNReal t : ℝ≥0∞) : EReal) * binaryRelativeEntropy p y) ∧
    (∀ p q : unitInterval, 0 ≤ binaryRelativeEntropy p q) ∧
    (∀ p q : unitInterval, binaryRelativeEntropy p q = 0 ↔ p = q) ∧
    (∀ q p : unitInterval,
      binaryRelativeEntropy q q ≤ binaryRelativeEntropy p q ∧
        (binaryRelativeEntropy p q = binaryRelativeEntropy q q → p = q)) ∧
    ∀ p q : unitInterval,
      binaryRelativeEntropy p p ≤ binaryRelativeEntropy p q ∧
        (binaryRelativeEntropy p q = binaryRelativeEntropy p p → q = p) := by
  have hbridge : ∀ p q : unitInterval,
      binaryRelativeEntropy p q =
        (MathlibExt.InformationTheory.binaryRelativeEntropy p q : EReal) :=
    fun p q => (binaryRelativeEntropy_spec p q).2.2.2.2.2.2.2.2.1
  have hzero : ∀ p q : unitInterval, binaryRelativeEntropy p q = 0 ↔ p = q := by
    intro p q
    rw [hbridge, ← EReal.coe_ennreal_zero, EReal.coe_ennreal_eq_coe_ennreal_iff,
      MathlibExt.InformationTheory.binaryRelativeEntropy_eq_zero_iff]
  have hnn : ∀ p q : unitInterval, 0 ≤ binaryRelativeEntropy p q :=
    fun p q => (binaryRelativeEntropy_spec p q).2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, hnn, hzero, ?_, ?_⟩
  · intro x y q t
    rw [hbridge, hbridge, hbridge, ← EReal.coe_ennreal_mul, ← EReal.coe_ennreal_mul,
      ← EReal.coe_ennreal_add, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact MathlibExt.InformationTheory.binaryRelativeEntropy_convexComb_le x y q t
  · intro p x y t
    unfold binaryRelativeEntropy
    rw [weight_mul_add (unitInterval.symm t) (term_ne_bot _ _) (term_ne_bot _ _),
      weight_mul_add t (term_ne_bot _ _) (term_ne_bot _ _)]
    have hcomb1 : ((Set.Icc.convexComb x y t : unitInterval) : ℝ) =
        (1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (y : ℝ) := Set.Icc.coe_convexComb x y t
    have hcomb2 : 1 - ((Set.Icc.convexComb x y t : unitInterval) : ℝ) =
        (1 - (t : ℝ)) * (1 - (x : ℝ)) + (t : ℝ) * (1 - (y : ℝ)) := by
      rw [hcomb1]; ring
    rw [hcomb2, hcomb1]
    have hT1 := binaryRelativeEntropyTerm_convex_right p.2.1 x.2.1 y.2.1 t
    have hT2 := binaryRelativeEntropyTerm_convex_right
      (sub_nonneg.mpr p.2.2) (sub_nonneg.mpr x.2.2) (sub_nonneg.mpr y.2.2) t
    have hrearr :
        (((unitInterval.toNNReal (unitInterval.symm t) : ℝ≥0∞) : EReal) *
            binaryRelativeEntropyTerm p x +
          ((unitInterval.toNNReal (unitInterval.symm t) : ℝ≥0∞) : EReal) *
            binaryRelativeEntropyTerm (1 - (p : ℝ)) (1 - (x : ℝ))) +
        (((unitInterval.toNNReal t : ℝ≥0∞) : EReal) *
            binaryRelativeEntropyTerm p y +
          ((unitInterval.toNNReal t : ℝ≥0∞) : EReal) *
            binaryRelativeEntropyTerm (1 - (p : ℝ)) (1 - (y : ℝ))) =
        (((unitInterval.toNNReal (unitInterval.symm t) : ℝ≥0∞) : EReal) *
            binaryRelativeEntropyTerm p x +
          ((unitInterval.toNNReal t : ℝ≥0∞) : EReal) *
            binaryRelativeEntropyTerm p y) +
        (((unitInterval.toNNReal (unitInterval.symm t) : ℝ≥0∞) : EReal) *
            binaryRelativeEntropyTerm (1 - (p : ℝ)) (1 - (x : ℝ)) +
          ((unitInterval.toNNReal t : ℝ≥0∞) : EReal) *
            binaryRelativeEntropyTerm (1 - (p : ℝ)) (1 - (y : ℝ))) := by
      ac_rfl
    rw [hrearr]
    exact add_le_add hT1 hT2
  · intro q p
    rw [(hzero q q).mpr rfl]
    exact ⟨hnn p q, fun h => (hzero p q).mp h⟩
  · intro p q
    rw [(hzero p p).mpr rfl]
    exact ⟨hnn p q, fun h => ((hzero p q).mp h).symm⟩

end InformationTheory
