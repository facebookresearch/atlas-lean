/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryRelativeEntropyOrder
import MathlibExt.InformationTheory.Pinsker

open Set Filter Topology
open scoped ENNReal NNReal unitInterval
open MathlibExt.InformationTheory

namespace MathlibExtTest.InformationTheory.BinaryRelativeEntropyOrder

private noncomputable abbrev quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev threeQuarter : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩

private lemma quarter_ne_zero : quarter ≠ 0 :=
  fun h => (by norm_num : (1 / 4 : ℝ) ≠ 0) (congrArg Subtype.val h)
private lemma quarter_ne_one : quarter ≠ 1 :=
  fun h => (by norm_num : (1 / 4 : ℝ) ≠ 1) (congrArg Subtype.val h)
private lemma half_ne_zero : half ≠ 0 :=
  fun h => (by norm_num : (1 / 2 : ℝ) ≠ 0) (congrArg Subtype.val h)
private lemma half_ne_one : half ≠ 1 :=
  fun h => (by norm_num : (1 / 2 : ℝ) ≠ 1) (congrArg Subtype.val h)
private lemma threeQuarter_ne_zero : threeQuarter ≠ 0 :=
  fun h => (by norm_num : (3 / 4 : ℝ) ≠ 0) (congrArg Subtype.val h)
private lemma threeQuarter_ne_one : threeQuarter ≠ 1 :=
  fun h => (by norm_num : (3 / 4 : ℝ) ≠ 1) (congrArg Subtype.val h)
private lemma quarter_ne_half : quarter ≠ half :=
  fun h => (by norm_num : (1 / 4 : ℝ) ≠ 1 / 2) (congrArg Subtype.val h)
private lemma quarter_le_half : quarter ≤ half := by
  change (1 / 4 : ℝ) ≤ 1 / 2
  norm_num
private lemma half_le_threeQuarter : half ≤ threeQuarter := by
  change (1 / 2 : ℝ) ≤ 3 / 4
  norm_num
private lemma symm_quarter : σ quarter = threeQuarter := by
  ext
  rw [unitInterval.coe_symm_eq]
  norm_num [quarter, threeQuarter]
private lemma symm_half : σ half = half := by
  ext
  rw [unitInterval.coe_symm_eq]
  norm_num [half]

/- Real values of the divergence at an interior reference parameter, through main's
`binaryRelativeEntropy_eq_ofReal`; the two-term formula is nonnegative by main's binary Pinsker
inequality. -/
private lemma toReal_formula (x : unitInterval) {q : unitInterval} (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) : (binaryRelativeEntropy x q).toReal =
      (x : ℝ) * Real.log (x / q) + (1 - (x : ℝ)) * Real.log ((1 - x) / (1 - q)) := by
  rw [binaryRelativeEntropy_eq_ofReal x q (fun h => absurd h hq0) (fun h => absurd h hq1)]
  exact ENNReal.toReal_ofReal ((mul_nonneg zero_le_two (sq_nonneg _)).trans
    (MathlibExt.InformationTheory.Pinsker.binary_pinsker_of_mem_Icc x.2.1 x.2.2
      (unitInterval.coe_pos.2 (unitInterval.pos_iff_ne_zero.2 hq0))
      (unitInterval.coe_lt_one.2 (unitInterval.lt_one_iff_ne_one.2 hq1))))

/- Finiteness at an interior reference parameter, through main's
`binaryRelativeEntropy_eq_top_iff`. -/
private lemma ne_top_of_interior (x : unitInterval) {q : unitInterval} (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) : binaryRelativeEntropy x q ≠ ∞ :=
  (binaryRelativeEntropy_eq_top_iff x q).not.2 (by simp [hq0, hq1])

/-- The divergence of the point mass at zero from a fair coin is $\log 2$. -/
private lemma toReal_zero_half : (binaryRelativeEntropy 0 half).toReal = Real.log 2 := by
  rw [toReal_formula 0 half_ne_zero half_ne_one]
  norm_num [half]

/-- The divergence of the point mass at zero from $\mathrm{Ber}(3/4)$ is $\log 4$. -/
private lemma toReal_zero_threeQuarter :
    (binaryRelativeEntropy 0 threeQuarter).toReal = Real.log 4 := by
  rw [toReal_formula 0 threeQuarter_ne_zero threeQuarter_ne_one]
  norm_num [threeQuarter]

/-- `ereal_binaryRelativeEntropy_eq_coe` keeps the order of the arguments: the extended-real
divergence of the point mass at zero from a fair coin is $\log 2$, while the divergence of a fair
coin from the point mass at zero is $\infty$ in both forms. -/
example : _root_.InformationTheory.binaryRelativeEntropy 0 half = ((Real.log 2 : ℝ) : EReal) ∧
    binaryRelativeEntropy half 0 = ∞ ∧
      _root_.InformationTheory.binaryRelativeEntropy half 0 = ⊤ := by
  have htop : binaryRelativeEntropy half 0 = ∞ :=
    (binaryRelativeEntropy_eq_top_iff half 0).2 (.inl ⟨rfl, half_ne_zero⟩)
  refine ⟨?_, htop, ?_⟩
  · rw [ereal_binaryRelativeEntropy_eq_coe,
      ← EReal.coe_ennreal_toReal (ne_top_of_interior 0 half_ne_zero half_ne_one), toReal_zero_half]
  · rw [ereal_binaryRelativeEntropy_eq_coe, htop, EReal.coe_ennreal_top]

/-- `binaryRelativeEntropy_symm_symm`: $d(3/4, 1/2) = d(1/4, 1/2)$. -/
example : binaryRelativeEntropy threeQuarter half = binaryRelativeEntropy quarter half := by
  have h := binaryRelativeEntropy_symm_symm quarter half
  rwa [symm_quarter, symm_half] at h

/-- `binaryRelativeEntropy_add_le_of_le_of_le` at $0 \le 1/4 \le 1/2$. -/
example : binaryRelativeEntropy 0 quarter + binaryRelativeEntropy quarter half ≤
    binaryRelativeEntropy 0 half :=
  binaryRelativeEntropy_add_le_of_le_of_le unitInterval.nonneg' quarter_le_half

/-- `binaryRelativeEntropy_add_le_of_ge_of_ge` at $1 \ge 3/4 \ge 1/2$. -/
example : binaryRelativeEntropy 1 threeQuarter + binaryRelativeEntropy threeQuarter half ≤
    binaryRelativeEntropy 1 half :=
  binaryRelativeEntropy_add_le_of_ge_of_ge unitInterval.le_one' half_le_threeQuarter

/-- `binaryRelativeEntropy_antitoneOn_left`: moving the first parameter from $0$ to $1/4$
toward the reference $1/2$ lowers the divergence. -/
example : binaryRelativeEntropy quarter half ≤ binaryRelativeEntropy 0 half :=
  binaryRelativeEntropy_antitoneOn_left half unitInterval.nonneg' quarter_le_half
    unitInterval.nonneg'

/-- `binaryRelativeEntropy_monotoneOn_left`: moving the first parameter from $3/4$ to $1$,
away from the reference $1/2$, raises the divergence. -/
example : binaryRelativeEntropy threeQuarter half ≤ binaryRelativeEntropy 1 half :=
  binaryRelativeEntropy_monotoneOn_left half half_le_threeQuarter
    (half_le_threeQuarter.trans unitInterval.le_one') unitInterval.le_one'

/-- `binaryRelativeEntropy_monotoneOn_right` reaches the endpoint $q = 1$, where the
divergence of the point mass at zero is infinite. -/
example : binaryRelativeEntropy 0 half ≤ binaryRelativeEntropy 0 1 ∧
    binaryRelativeEntropy 0 1 = ∞ :=
  ⟨binaryRelativeEntropy_monotoneOn_right 0 unitInterval.nonneg' unitInterval.nonneg'
      unitInterval.le_one',
    (binaryRelativeEntropy_eq_top_iff 0 1).2 (.inr ⟨rfl, zero_ne_one⟩)⟩

/-- `binaryRelativeEntropy_monotoneOn_right` with finite values: $\log 2 \le \log 4$. -/
example : (binaryRelativeEntropy 0 half).toReal ≤ (binaryRelativeEntropy 0 threeQuarter).toReal :=
  ENNReal.toReal_mono (ne_top_of_interior 0 threeQuarter_ne_zero threeQuarter_ne_one)
    (binaryRelativeEntropy_monotoneOn_right 0 unitInterval.nonneg' unitInterval.nonneg'
      half_le_threeQuarter)

/-- `binaryRelativeEntropy_antitoneOn_right`: for the point mass at one, the divergence from
$\mathrm{Ber}(3/4)$ is at most that from $\mathrm{Ber}(1/2)$. -/
example : binaryRelativeEntropy 1 threeQuarter ≤ binaryRelativeEntropy 1 half :=
  binaryRelativeEntropy_antitoneOn_right 1 unitInterval.le_one' unitInterval.le_one'
    half_le_threeQuarter

/-- `lowerSemicontinuous_binaryRelativeEntropy` at the corner $(1, 0)$, where the divergence
is infinite: near the corner it exceeds $1$. -/
example : ∀ᶠ z : unitInterval × unitInterval in 𝓝 (1, 0),
    1 < binaryRelativeEntropy z.1 z.2 :=
  lowerSemicontinuous_binaryRelativeEntropy (1, 0) 1 (by
    change 1 < binaryRelativeEntropy 1 0
    rw [(binaryRelativeEntropy_eq_top_iff 1 0).2 (.inl ⟨rfl, one_ne_zero⟩)]
    exact ENNReal.one_lt_top)

/-- `continuousAt_binaryRelativeEntropy` at $(0, 1/2)$, the endpoint $x = 0$ included: near
this point the divergence stays below $d(0, 1/2) + 1$. -/
example : ∀ᶠ z : unitInterval × unitInterval in 𝓝 (0, half),
    binaryRelativeEntropy z.1 z.2 < binaryRelativeEntropy 0 half + 1 := by
  have hc := continuousAt_binaryRelativeEntropy (x := 0) half_ne_zero half_ne_one
  have hlt : binaryRelativeEntropy 0 half < binaryRelativeEntropy 0 half + 1 :=
    ENNReal.lt_add_right (ne_top_of_interior 0 half_ne_zero half_ne_one) one_ne_zero
  exact Filter.Tendsto.eventually hc (gt_mem_nhds hlt)

/-- `continuousAt_toReal_binaryRelativeEntropy` at $(1, 1/2)$, the endpoint $x = 1$ included:
near this point the real divergence stays below $\log 2 + 1$. -/
example : ∀ᶠ z : unitInterval × unitInterval in 𝓝 (1, half),
    (binaryRelativeEntropy z.1 z.2).toReal < Real.log 2 + 1 := by
  have h1 : (binaryRelativeEntropy 1 half).toReal = Real.log 2 := by
    rw [toReal_formula 1 half_ne_zero half_ne_one]
    norm_num [half]
  have h := Filter.Tendsto.eventually
    (continuousAt_toReal_binaryRelativeEntropy (x := 1) half_ne_zero half_ne_one)
    (gt_mem_nhds (lt_add_one (binaryRelativeEntropy 1 half).toReal))
  rwa [h1] at h

/-- `le_sSup_mul_binaryRelativeEntropy_le_iff`: with weight $1$ and budget $d(0, 1/2)$, the
largest admissible parameter for the sample mean $0$ is at least $1/2$ and below $3/4$. -/
example : half ≤
      sSup {q : unitInterval | 1 * binaryRelativeEntropy 0 q ≤ binaryRelativeEntropy 0 half} ∧
    ¬ threeQuarter ≤
      sSup {q : unitInterval | 1 * binaryRelativeEntropy 0 q ≤ binaryRelativeEntropy 0 half} := by
  refine ⟨(le_sSup_mul_binaryRelativeEntropy_le_iff ENNReal.one_ne_top
    unitInterval.nonneg').2 (by simp), ?_⟩
  rw [le_sSup_mul_binaryRelativeEntropy_le_iff ENNReal.one_ne_top unitInterval.nonneg', one_mul]
  intro h
  have h' := ENNReal.toReal_mono (ne_top_of_interior 0 half_ne_zero half_ne_one) h
  rw [toReal_zero_half, toReal_zero_threeQuarter] at h'
  exact absurd h' (not_le.2 (Real.log_lt_log (by norm_num) (by norm_num)))

/-- `le_sSup_mul_binaryRelativeEntropy_le_iff` with zero weight: every parameter is admissible,
so the supremum is one. -/
example (x : unitInterval) (c : ℝ≥0∞) :
    sSup {q : unitInterval | 0 * binaryRelativeEntropy x q ≤ c} = 1 :=
  le_antisymm unitInterval.le_one'
    ((le_sSup_mul_binaryRelativeEntropy_le_iff ENNReal.zero_ne_top unitInterval.le_one').2
      (by simp))

/-- `toReal_binaryRelativeEntropy_sub_toReal` at the endpoint $x = 1$: only the first term
remains, $d(1, 1/2) - d(1, 1/4) = \log((1/4)/(1/2))$. -/
example : (binaryRelativeEntropy 1 half).toReal - (binaryRelativeEntropy 1 quarter).toReal =
    Real.log ((1 / 4) / (1 / 2)) := by
  rw [toReal_binaryRelativeEntropy_sub_toReal quarter_ne_zero quarter_ne_one half_ne_zero
    half_ne_one]
  norm_num [quarter, half]

/-- `toReal_binaryRelativeEntropy_le_sub` and `toReal_binaryRelativeEntropy_pos` at the
endpoint $x = 0$, with $\theta = 1/4$ and $p = 1/2$: the gap is at least
$d(1/4, 1/2) > 0$, and it equals $\log 2 - \log(4/3)$. -/
example : 0 < (binaryRelativeEntropy quarter half).toReal ∧
    (binaryRelativeEntropy quarter half).toReal ≤ Real.log 2 - Real.log (4 / 3) := by
  have h0q : (binaryRelativeEntropy 0 quarter).toReal = Real.log (4 / 3) := by
    rw [toReal_formula 0 quarter_ne_zero quarter_ne_one]
    norm_num [quarter]
  refine ⟨toReal_binaryRelativeEntropy_pos quarter_ne_half half_ne_zero half_ne_one, ?_⟩
  have h := toReal_binaryRelativeEntropy_le_sub unitInterval.nonneg' quarter_le_half half_ne_one
  rwa [toReal_zero_half, h0q] at h

end MathlibExtTest.InformationTheory.BinaryRelativeEntropyOrder

namespace MathlibExtTest.InformationTheory.BernoulliRelativeEntropy

open MeasureTheory ProbabilityTheory MathlibExt.InformationTheory

/-- The success probability `1/2`. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The success probability `1/4`. -/
noncomputable def quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

/-- On `ℝ`, for the laws of a reward paying `1` with probability `1/2` or `1/4` and `0`
otherwise, the divergence is `(1/2) log 2 + (1/2) log (2/3) = (1/2) log (4/3)`. -/
example :
    _root_.InformationTheory.klDiv (bernoulliMeasure (1 : ℝ) 0 half)
        (bernoulliMeasure (1 : ℝ) 0 quarter) = ENNReal.ofReal (Real.log (4 / 3) / 2) := by
  rw [klDiv_bernoulliMeasure one_ne_zero,
    binaryRelativeEntropy_eq_ofReal half quarter
      (fun h ↦ absurd (congrArg Subtype.val h) (by simp [quarter]))
      (fun h ↦ absurd (congrArg Subtype.val h) (by norm_num [quarter]))]
  congr 1
  simp only [half, quarter]
  rw [show (1 / 2 : ℝ) / (1 / 4) = 2 by norm_num, show (1 - 1 / 2 : ℝ) / (1 - 1 / 4) = 2 / 3 by
    norm_num, show (4 / 3 : ℝ) = 2 * (2 / 3) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

/-- The order of the two points does not matter: the same value with `0` and `1` swapped. -/
example :
    _root_.InformationTheory.klDiv (bernoulliMeasure (0 : ℝ) 1 half)
        (bernoulliMeasure (0 : ℝ) 1 quarter) =
      _root_.InformationTheory.klDiv (bernoulliMeasure (1 : ℝ) 0 half)
        (bernoulliMeasure (1 : ℝ) 0 quarter) := by
  rw [klDiv_bernoulliMeasure zero_ne_one, klDiv_bernoulliMeasure one_ne_zero]

/-- On `Bool`, with `true` and `false`, it is the binary relative entropy of its definition. -/
example :
    _root_.InformationTheory.klDiv (bernoulliMeasure true false half)
        (bernoulliMeasure true false quarter) = binaryRelativeEntropy half quarter :=
  klDiv_bernoulliMeasure (by decide) half quarter

/-- On `ℕ`, equal parameters give `0`. -/
example (p : unitInterval) :
    _root_.InformationTheory.klDiv (bernoulliMeasure (2 : ℕ) 5 p) (bernoulliMeasure (2 : ℕ) 5 p) =
      0 := by
  rw [klDiv_bernoulliMeasure (by norm_num) p p, binaryRelativeEntropy_eq_zero_iff]

/-- A support mismatch gives `∞`: the point mass at `1` against the point mass at `0`. -/
example :
    _root_.InformationTheory.klDiv (bernoulliMeasure (1 : ℝ) 0 1) (bernoulliMeasure (1 : ℝ) 0 0) =
      ⊤ := by
  rw [klDiv_bernoulliMeasure one_ne_zero, binaryRelativeEntropy_eq_top_iff]
  exact Or.inl ⟨rfl, fun h ↦ by simpa using congrArg Subtype.val h⟩

/-- The points must be distinct: with `x = y = 0` both laws are the point mass at `0`, of
divergence `0`, while `d(1, 0) = ∞`. -/
example :
    _root_.InformationTheory.klDiv (bernoulliMeasure (0 : ℝ) 0 1) (bernoulliMeasure (0 : ℝ) 0 0) =
      0 ∧ binaryRelativeEntropy 1 0 = ⊤ := by
  refine ⟨by simp [_root_.InformationTheory.klDiv_self], ?_⟩
  rw [binaryRelativeEntropy_eq_top_iff]
  exact Or.inl ⟨rfl, fun h ↦ by simpa using congrArg Subtype.val h⟩

/--
info: 'MathlibExt.InformationTheory.klDiv_bernoulliMeasure' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms klDiv_bernoulliMeasure

end MathlibExtTest.InformationTheory.BernoulliRelativeEntropy

namespace MathlibExtTest.InformationTheory.BinaryRelativeEntropyOrder

open ProbabilityTheory

/-- No successes, the frequency $x = 0$: $(1 - p)^n \le \exp(-n \, d(0, p))$. -/
example (n : ℕ) (hn : 1 ≤ n) (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (1 - (p : ℝ)) ^ n ≤ Real.exp (-(n : ℝ) * (binaryRelativeEntropy 0 p).toReal) := by
  have h := choose_mul_pow_mul_pow_le_exp_neg_binaryRelativeEntropy hn (Nat.zero_le n) p hp0 hp1
    0 (by simp)
  simpa using h

/-- All successes, the frequency $x = 1$: $p^n \le \exp(-n \, d(1, p))$. -/
example (n : ℕ) (hn : 1 ≤ n) (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (p : ℝ) ^ n ≤ Real.exp (-(n : ℝ) * (binaryRelativeEntropy 1 p).toReal) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := choose_mul_pow_mul_pow_le_exp_neg_binaryRelativeEntropy hn le_rfl p hp0 hp1 1
    (by rw [div_self hnR]; simp)
  simpa using h

/-- An interior frequency: one success in four fair trials, $x = 1/4$. -/
example : ((4 : ℕ).choose 1 : ℝ) * (half : ℝ) ^ 1 * (1 - (half : ℝ)) ^ (4 - 1) ≤
    Real.exp (-((4 : ℕ) : ℝ) * (binaryRelativeEntropy quarter half).toReal) :=
  choose_mul_pow_mul_pow_le_exp_neg_binaryRelativeEntropy (by norm_num) (by norm_num) half
    (by norm_num [half]) (by norm_num [half]) quarter (by norm_num [quarter])

/-- The binomial mass in the previous example is $4 \cdot \tfrac12 \cdot \tfrac18 = \tfrac14$. -/
example : ((4 : ℕ).choose 1 : ℝ) * (half : ℝ) ^ 1 * (1 - (half : ℝ)) ^ (4 - 1) = 1 / 4 := by
  norm_num [half, Nat.choose_one_right]

/--
info: 'ProbabilityTheory.choose_mul_pow_mul_pow_le_exp_neg_binaryRelativeEntropy' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms choose_mul_pow_mul_pow_le_exp_neg_binaryRelativeEntropy

end MathlibExtTest.InformationTheory.BinaryRelativeEntropyOrder
