/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import MathlibExt.Probability.ExpectedMaximum
import MathlibExt.Probability.Martingale.BipowerVariation
import Mathlib.Tactic

/-!
# The best of three Gaussian draws is on average 3/2 times the best of two

Draw independent values from one law on $\mathbb{R}$ and keep the largest. How much does a third
draw add to the best of two? For every symmetric law with a finite mean absolute value the mean of
the best of three is exactly $3/2$ times the mean of the best of two. For the standard Gaussian law
the two means are $1/\sqrt{\pi}$ and $3/(2\sqrt{\pi})$.

**Setting.** For a law $\nu$ on $\mathbb{R}$, $n$ independent draws from $\nu$ are the coordinates
$X_1, \dots, X_n$ of $\mathbb{R}^n$ under the product measure $\nu^{\otimes n}$, and
$\mathbb{E}$ is the integral against it. The law $\nu$ is symmetric when its image under
$x \mapsto -x$ is $\nu$.

* `integral_max_three_eq`: for three independent draws from one symmetric law on $\mathbb{R}$
  with a finite mean absolute value, $\mathbb{E} \max(X_1, X_2, X_3)$ is $3/2$ times the mean
  $\mathbb{E} \max(X_1, X_2)$ for two draws, and the latter is $\mathbb{E}|X_1 - X_2|/2$.
* `integral_max_gaussianReal`: for independent standard Gaussian draws,
  $\mathbb{E} \max(X_1, X_2) = 1/\sqrt{\pi}$ and $\mathbb{E} \max(X_1, X_2, X_3) = 3/(2\sqrt{\pi})$.

**Reading.** The best of two standard Gaussian draws is about $0.564$ on average and the best of
three about $0.846$ (tests).

## References

* H. A. David and H. N. Nagaraja, *Order Statistics*, 3rd ed., Wiley, 2003 (not read;
  unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.ExpectedMaximumOfThree

open MeasureTheory ProbabilityTheory

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

-- The coordinates of independent draws are independent.
private lemma iIndepFun_coord (n : ℕ) :
    iIndepFun (fun (k : Fin n) (x : Fin n → ℝ) => x k) (Measure.pi fun _ : Fin n => ν) :=
  iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)

-- Two different coordinates of independent draws have the law `ν ⊗ ν`.
private lemma map_pair {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin n => ν).map (fun x => (x i, x j)) = ν.prod ν := by
  rw [((iIndepFun_coord (ν := ν) n).indepFun hij).map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable,
    (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq,
    (measurePreserving_eval (fun _ : Fin n => ν) j).map_eq]

-- The mean of a continuous function of two different coordinates.
private lemma integral_pair {n : ℕ} {i j : Fin n} (hij : i ≠ j) {g : ℝ × ℝ → ℝ}
    (hg : Continuous g) :
    ∫ x, g (x i, x j) ∂(Measure.pi fun _ : Fin n => ν) = ∫ p, g p ∂(ν.prod ν) := by
  rw [← map_pair hij, integral_map (by fun_prop) hg.aestronglyMeasurable]

-- A coordinate of independent draws is integrable when `ν` has a finite mean absolute value.
private lemma integrable_coord {n : ℕ} (hint : Integrable id ν) (i : Fin n) :
    Integrable (fun x : Fin n → ℝ => x i) (Measure.pi fun _ : Fin n => ν) :=
  ((measurePreserving_eval (fun _ : Fin n => ν) i).integrable_comp
    aestronglyMeasurable_id).2 hint

-- A symmetric law has mean `0`.
omit [IsProbabilityMeasure ν] in
private lemma integral_id_eq_zero (hsymm : ν.map (fun x => -x) = ν) : ∫ x, x ∂ν = 0 := by
  have h : ∫ x, x ∂ν = ∫ x, -x ∂ν := by
    conv_lhs => rw [← hsymm]
    exact integral_map (φ := fun x : ℝ => -x) measurable_neg.aemeasurable (f := fun x => x)
      (by fun_prop)
  rw [integral_neg] at h
  linarith

-- The largest of three numbers minus the smallest is half the sum of their distances.
private lemma max_sub_min (a b c : ℝ) :
    max a (max b c) - min a (min b c) = (|a - b| + |b - c| + |c - a|) / 2 := by
  simp only [abs_eq_max_neg, max_def, min_def]
  split_ifs <;> linarith

/-- **For three independent draws from one symmetric law on ℝ with a finite mean absolute value,
the best of three is on average 3/2 times the best of two.** Let $\nu$ be a probability law on
$\mathbb{R}$ whose image under $x \mapsto -x$ is $\nu$, with $\int |x| \, d\nu(x) < \infty$. Let
$X_1, X_2, X_3$ be the coordinates under $\nu \otimes \nu \otimes \nu$ and $Y_1, Y_2$ those under
$\nu \otimes \nu$. Then $\mathbb{E} \max(X_1, X_2, X_3) = \frac{3}{2} \mathbb{E} \max(Y_1, Y_2)$
and $\mathbb{E} \max(Y_1, Y_2) = \mathbb{E} |Y_1 - Y_2| / 2$.

Source: derived here. Background: H. A. David and H. N. Nagaraja, *Order Statistics*, 3rd ed.,
Wiley, 2003 (not read; unverified). -/
theorem integral_max_three_eq (hsymm : ν.map (fun x => -x) = ν) (hint : Integrable id ν) :
    ∫ x, max (x 0) (max (x 1) (x 2)) ∂(Measure.pi fun _ : Fin 3 => ν) =
        3 / 2 * ∫ x, max (x 0) (x 1) ∂(Measure.pi fun _ : Fin 2 => ν) ∧
      ∫ x, max (x 0) (x 1) ∂(Measure.pi fun _ : Fin 2 => ν) =
        (∫ x, |x 0 - x 1| ∂(Measure.pi fun _ : Fin 2 => ν)) / 2 := by
  set P3 := Measure.pi fun _ : Fin 3 => ν
  set P2 := Measure.pi fun _ : Fin 2 => ν
  set J := ∫ p, |p.1 - p.2| ∂(ν.prod ν)
  have hcont : Continuous fun p : ℝ × ℝ => |p.1 - p.2| := by fun_prop
  -- the three pairs, and the pair of two draws, have the same mean distance
  have h01 : ∫ x, |x 0 - x 1| ∂P3 = J := integral_pair (by decide) hcont
  have h12 : ∫ x, |x 1 - x 2| ∂P3 = J := integral_pair (by decide) hcont
  have h20 : ∫ x, |x 2 - x 0| ∂P3 = J := integral_pair (by decide) hcont
  have h2 : ∫ x, |x 0 - x 1| ∂P2 = J := integral_pair (by decide) hcont
  -- the best of two
  have hmax2 : ∫ x, max (x 0) (x 1) ∂P2 = J / 2 := by
    obtain ⟨-, h⟩ := MathlibExt.Probability.ExpectedMaximum.integral_max_eq_add_integral_abs
      (integrable_coord (ν := ν) hint (0 : Fin 2)) (integrable_coord (ν := ν) hint (1 : Fin 2))
    have hm : ∀ i : Fin 2, ∫ x, x i ∂P2 = 0 := by
      intro i
      have hmap : P2.map (fun x : Fin 2 → ℝ => x i) = ν :=
        (measurePreserving_eval (fun _ : Fin 2 => ν) i).map_eq
      rw [← integral_id_eq_zero hsymm, ← hmap]
      exact (integral_map (μ := P2) (φ := fun x : Fin 2 → ℝ => x i)
        (measurable_pi_apply i).aemeasurable (f := fun y : ℝ => y) aestronglyMeasurable_id).symm
    rw [h 0 (hm 0) (hm 1), h2]
    ring
  -- integrability of the largest and the smallest of three draws
  have hi : ∀ i : Fin 3, Integrable (fun x : Fin 3 → ℝ => x i) P3 := integrable_coord hint
  have hmaxi : Integrable (fun x : Fin 3 → ℝ => max (x 0) (max (x 1) (x 2))) P3 :=
    (hi 0).sup ((hi 1).sup (hi 2))
  have hmini : Integrable (fun x : Fin 3 → ℝ => min (x 0) (min (x 1) (x 2))) P3 :=
    (hi 0).inf ((hi 1).inf (hi 2))
  -- negating every draw keeps their law, so the smallest has minus the mean of the largest
  have hneg : MeasurePreserving (fun (x : Fin 3 → ℝ) (i : Fin 3) => -x i) P3 P3 :=
    measurePreserving_pi _ _ fun _ => ⟨measurable_neg, hsymm⟩
  have hmin : ∫ x, min (x 0) (min (x 1) (x 2)) ∂P3 =
      -∫ x, max (x 0) (max (x 1) (x 2)) ∂P3 := by
    have : ∫ x, max (x 0) (max (x 1) (x 2)) ∂P3 =
        ∫ x, max (-x 0) (max (-x 1) (-x 2)) ∂P3 := by
      conv_lhs => rw [← hneg.map_eq]
      rw [integral_map hneg.measurable.aemeasurable (by fun_prop)]
    rw [this, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [max_neg_neg, neg_neg]
  -- the largest minus the smallest
  have hdiff : ∫ x, max (x 0) (max (x 1) (x 2)) ∂P3 - ∫ x, min (x 0) (min (x 1) (x 2)) ∂P3 =
      3 * J / 2 := by
    rw [← integral_sub hmaxi hmini]
    simp_rw [max_sub_min]
    have ha : ∀ i j : Fin 3, Integrable (fun x : Fin 3 → ℝ => |x i - x j|) P3 :=
      fun i j => ((hi i).sub (hi j)).abs
    have h012 : Integrable (fun x : Fin 3 → ℝ => |x 0 - x 1| + |x 1 - x 2|) P3 :=
      (ha 0 1).add (ha 1 2)
    rw [integral_div, integral_add h012 (ha 2 0), integral_add (ha 0 1) (ha 1 2), h01, h12, h20]
    ring
  rw [hmin] at hdiff
  refine ⟨?_, by rw [hmax2, h2]⟩
  rw [hmax2]
  linarith

/-- **For independent standard Gaussian draws, the best of two is on average $1/\sqrt{\pi}$ and the
best of three $3/(2\sqrt{\pi})$.** Let $X_1, X_2, X_3$ be the coordinates under the product of
three standard Gaussian laws $N(0, 1)$ and $Y_1, Y_2$ those under the product of two. Then
$\mathbb{E} \max(Y_1, Y_2) = 1/\sqrt{\pi}$ and $\mathbb{E} \max(X_1, X_2, X_3) = 3/(2\sqrt{\pi})$.

Source: derived here, from the symmetric case above and the mean absolute value $\sqrt{2/\pi}$ of
a standard Gaussian. Background: H. A. David and H. N. Nagaraja, *Order Statistics*, 3rd ed.,
Wiley, 2003 (not read; unverified). -/
theorem integral_max_gaussianReal :
    ∫ x, max (x 0) (x 1) ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) = 1 / √Real.pi ∧
      ∫ x, max (x 0) (max (x 1) (x 2)) ∂(Measure.pi fun _ : Fin 3 => gaussianReal 0 1) =
        3 / (2 * √Real.pi) := by
  have hsymm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hint : Integrable id (gaussianReal (0 : ℝ) 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  obtain ⟨h3, h2⟩ := integral_max_three_eq hsymm hint
  set P2 := Measure.pi fun _ : Fin 2 => gaussianReal (0 : ℝ) 1
  -- the difference of two draws is Gaussian of variance `2`
  have hX : HasLaw (fun x : Fin 2 → ℝ => x 0) (gaussianReal 0 1) P2 :=
    ⟨(measurable_pi_apply 0).aemeasurable, (measurePreserving_eval _ 0).map_eq⟩
  have hY : HasLaw (fun x : Fin 2 → ℝ => -x 1) (gaussianReal 0 1) P2 := by
    have : HasLaw (fun x : Fin 2 → ℝ => x 1) (gaussianReal 0 1) P2 :=
      ⟨(measurable_pi_apply 1).aemeasurable, (measurePreserving_eval _ 1).map_eq⟩
    have h := gaussianReal_neg this
    rw [neg_zero] at h
    exact h
  have hind : IndepFun (fun x : Fin 2 → ℝ => x 0) (fun x : Fin 2 → ℝ => -x 1) P2 :=
    ((iIndepFun_coord (ν := gaussianReal 0 1) 2).indepFun (by decide : (0 : Fin 2) ≠ 1)).comp
      measurable_id measurable_neg
  have hlaw := gaussianReal_add_gaussianReal_of_indepFun hind hX hY
  have hdiff : ∫ x, |x 0 - x 1| ∂P2 = 2 / √Real.pi := by
    have e : ∫ x, |x 0 - x 1| ∂P2 = ∫ y, |y| ∂(P2.map ((fun x : Fin 2 → ℝ => x 0) +
        fun x : Fin 2 → ℝ => -x 1)) := by
      rw [integral_map (by fun_prop) (by fun_prop)]
      rfl
    rw [e, hlaw, add_zero]
    -- `N(0, 2)` is the image of `N(0, 1)` by `y ↦ √2 y`
    have hscale : gaussianReal (0 : ℝ) (1 + 1) = (gaussianReal 0 1).map (√2 * ·) := by
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1
      ext
      simp
      norm_num
    rw [hscale, integral_map (by fun_prop) (by fun_prop)]
    simp_rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    rw [integral_const_mul, MathlibExt.Probability.Martingale.integral_abs_gaussianReal,
      ← Real.sqrt_mul (by norm_num), show (2 : ℝ) * (2 / Real.pi) = 2 ^ 2 / Real.pi by ring,
      Real.sqrt_div' _ Real.pi_pos.le, Real.sqrt_sq (by norm_num)]
  have hpi : (0 : ℝ) < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  constructor
  · rw [h2, hdiff]
    field_simp
  · rw [h3, h2, hdiff]
    field_simp

end MathlibExt.Probability.ExpectedMaximumOfThree
