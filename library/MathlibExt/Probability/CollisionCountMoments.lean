/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Constructions.Pi
import MathlibExt.Probability.Distributions.FiniteMultinomialHistogram
import MathlibExt.Probability.Distributions.MultinomialFactorialMoment
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Nat.Choose.Cast

/-! # First and second moments of counts of matching sample values -/

public section

namespace ProbabilityTheory
namespace CollisionMoments

open Finset MeasureTheory

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

private abbrev H {n : ℕ} (x : Fin n → α) (i : α) := #{j | x j = i}
private abbrev ff (n r : ℕ) : ℝ := n.descFactorial r
private noncomputable abbrev draws (μ : Measure α) (n : ℕ) := Measure.pi (fun _ : Fin n ↦ μ)
private noncomputable abbrev weight (μ : Measure α) (i : α) := μ.real {i}

-- Lift the existing multinomial factorial identity to an expectation on the sample space.
private lemma factorial_average (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) (v : α → ℕ) :
    ∫ x, (∏ i, ff (H x i) (v i)) ∂draws μ n = ff n (∑ i, v i) * ∏ i, weight μ i ^ v i := by
  classical
  let p := weight μ
  have hp : ∑ i, p i = 1 := by simp [p, weight]
  let ν := multinomial n p (fun _ ↦ measureReal_nonneg) hp
  have ind : iIndepFun (fun j (x : Fin n → α) ↦ x j) (draws μ n) :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have law : HasLaw (H (n := n) (α := α)) ν.toMeasure (draws μ n) :=
    ind.hasLaw_fin_histogram (fun j ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) j).hasLaw)
  let F := fun y : α → ℕ ↦ ∏ i, ff (y i) (v i)
  have hF := (measurable_of_countable F).aestronglyMeasurable (μ := ν.toMeasure)
  have hI : Integrable F ν.toMeasure := by
    rw [← law.map_eq]; exact (integrable_map_measure
      (measurable_of_countable F).aestronglyMeasurable law.aemeasurable).mpr .of_finite
  change (∫ x, (F ∘ H) x ∂draws μ n) = _
  rw [law.integral_comp hF, ν.integral_eq_tsum F hI]
  have hw (y : α → ℕ) : (ν y).toReal = multinomialReal n p y :=
    ENNReal.toReal_ofReal (multinomialReal_nonneg (fun i ↦ show 0 ≤ p i from measureReal_nonneg) y)
  simp only [hw, smul_eq_mul]
  rw [tsum_eq_sum (s := piAntidiag univ n) (fun y hy ↦ by
    rw [multinomialReal_of_notMem hy, zero_mul])]
  let d := ∑ i, v i
  by_cases hd : d ≤ n
  · have hc : ff n d ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hd).ne'
    have e := sum_descFactorial_div_mul_multinomialReal v rfl hd hp
    change _ = ff n d * ∏ i, p i ^ v i
    rw [← e, mul_sum]; apply sum_congr rfl; intro y _
    change _ * F y = ff n d * (F y / ff n d * _); field_simp
  · rw [show ff n (∑ i, v i) = 0 by
      exact_mod_cast Nat.descFactorial_of_lt (lt_of_not_ge hd), zero_mul]
    apply sum_eq_zero; intro y hy; apply mul_eq_zero_of_right
    have sm := (mem_piAntidiag.mp hy).1
    obtain ⟨i, hi⟩ : ∃ i, y i < v i := by
      by_contra! h; exact hd ((sum_le_sum fun i _ ↦ h i).trans_eq sm)
    exact prod_eq_zero (mem_univ i) (show ff (y i) (v i) = 0 by
      exact_mod_cast Nat.descFactorial_of_lt hi)

omit [Fintype α] in
private lemma single_average [Finite α] (μ : Measure α) [IsProbabilityMeasure μ] (n r : ℕ) (i : α) :
    ∫ x, ff (H x i) r ∂draws μ n = ff n r * weight μ i ^ r := by
  let _ := Fintype.ofFinite α
  classical
  simpa [Pi.single_apply, apply_ite, ff] using factorial_average μ n (Pi.single i r)

omit [Fintype α] in
private lemma distinct_average [Finite α] (μ : Measure α) [IsProbabilityMeasure μ] (n r s : ℕ)
    {i j : α} (hij : i ≠ j) : ∫ x, ff (H x i) r * ff (H x j) s ∂draws μ n =
      ff n (r + s) * (weight μ i ^ r * weight μ j ^ s) := by
  let _ := Fintype.ofFinite α
  classical
  let v : α → ℕ := Pi.single i r + Pi.single j s
  have split (g : α → ℕ → ℝ) (hg : ∀ a, g a 0 = 1) : ∏ a, g a (v a) = g i r * g j s := by
    have eqn (a : α) : g a (v a) = (if a = i then g i r else 1) * (if a = j then g j s else 1) := by
      by_cases hi : a = i <;> by_cases hj : a = j <;> simp_all [v]
    simp only [eqn, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
  have e := factorial_average μ n v
  rw [show (∑ a, v a) = r + s by simp [v, sum_add_distrib, Pi.single_apply],
    split (fun a k ↦ weight μ a ^ k) (by simp)] at e
  have h (x : Fin n → α) := split (fun a k ↦ ff (H x a) k) (by simp [ff])
  simp only [h] at e; exact e

private lemma ff_succ (n k : ℕ) : ff n (k + 1) = ((n : ℝ) - k) * ff n k := by
  by_cases h : k ≤ n
  · simp only [ff, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h]
  · simp [ff, Nat.descFactorial_succ, Nat.descFactorial_of_lt (lt_of_not_ge h)]

private lemma ff_id (n : ℕ) : ff n 1 = n := by simp [ff]

-- When two factors refer to the same cell, their product also counts reused positions.
private lemma diag_id (n : ℕ) :
    ff n 1 * ff n 1 = ff n 2 + ff n 1 ∧
    ff n 2 * ff n 1 = ff n 3 + 2 * ff n 2 ∧
    ff n 2 * ff n 2 = ff n 4 + 4 * ff n 3 + 2 * ff n 2 := by
  have e₂ := ff_succ n 1; have e₃ := ff_succ n 2; have e₄ := ff_succ n 3
  norm_num only [Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat, ff_id] at e₂ e₃ e₄ ⊢
  rw [e₄, e₃, e₂]; exact ⟨by ring, by ring, by ring⟩

omit [Fintype α] in
private lemma mixed [Finite α] (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) (i j : α) :
    let U := fun (a : α) (k : ℕ) (x : Fin n → α) ↦ ff (H x a) k
    let p := weight μ
    (∫ x, U i 1 x * U j 1 x ∂draws μ n) = ff n 2 * p i * p j + (if i = j then n * p i else 0) ∧
    (∫ x, U i 2 x * U j 1 x ∂draws μ n) = ff n 3 * p i ^ 2 * p j +
      (if i = j then 2 * ff n 2 * p i ^ 2 else 0) ∧
    (∫ x, U i 2 x * U j 2 x ∂draws μ n) = ff n 4 * p i ^ 2 * p j ^ 2 +
      (if i = j then 4 * ff n 3 * p i ^ 3 + 2 * ff n 2 * p i ^ 2 else 0) := by
  intro U p
  by_cases h : i = j
  · subst j; simp only [↓reduceIte, U]
    simp_rw [(diag_id _).1, (diag_id _).2.1, (diag_id _).2.2]
    simp only [integral_add (Integrable.of_finite) (Integrable.of_finite), integral_const_mul,
      single_average, p]; simp only [ff_id, pow_one]; exact ⟨by ring, by ring, by ring⟩
  · simp only [ite_eq_right h, add_zero, U, distinct_average μ n _ _ h, Nat.reduceAdd, pow_one, p]
    exact ⟨by ring, by ring, by ring⟩

private abbrev A {n : ℕ} (x : Fin n → α) := ∑ i, ff (H x i) 2
private abbrev B {k l : ℕ} (w : (Fin k → α) × (Fin l → α)) :=
  ∑ i, ff (H w.1 i) 1 * ff (H w.2 i) 1

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private lemma sum_kernel (M : α → α → ℝ) (c : ℝ) (a b g : α → ℝ)
    (h : ∀ i j, M i j = c * (a i * b j) + if i = j then g i else 0) :
    ∑ i, ∑ j, M i j = c * ((∑ i, a i) * ∑ j, b j) + ∑ i, g i := by
  simp only [h, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [sum_mul_sum]; simp only [mul_sum]

private lemma self_moments (μ : Measure α) [IsProbabilityMeasure μ] (k : ℕ) :
    let p := weight μ
    let s := ∑ i, p i ^ 2
    let t := ∑ i, p i ^ 3
    (∫ x, A x ∂draws μ k) = ff k 2 * s ∧
    (∫ x, A x ^ 2 ∂draws μ k) = ff k 4 * s ^ 2 + 4 * ff k 3 * t + 2 * ff k 2 * s := by
  intro p s t
  constructor
  · simp only [A, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
      single_average, mul_sum, s, p]
  · have e (x : Fin k → α) : A x ^ 2 = ∑ i, ∑ j, ff (H x i) 2 * ff (H x j) 2 := by
      rw [A, sq, sum_mul_sum]
    simp_rw [e, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), (mixed μ k _ _).2.2]
    rw [sum_kernel _ (ff k 4) (fun i ↦ p i ^ 2) (fun i ↦ p i ^ 2)
      (fun i ↦ 4 * ff k 3 * p i ^ 3 + 2 * ff k 2 * p i ^ 2) (by
        intro i j; dsimp only [p]; split_ifs <;> ring)]
    simp only [sum_add_distrib, ← mul_sum, s, t, sq]; ring

private lemma cross_moments (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k l : ℕ) :
    let J := (draws μ k).prod (draws ν l)
    let p := weight μ
    let q := weight ν
    let s := ∑ i, p i ^ 2
    let t := ∑ i, p i * q i
    let u := ∑ i, p i * q i ^ 2
    let v := ∑ i, p i ^ 2 * q i
    (∫ w, B w ∂J) = k * l * t ∧
    (∫ w, B w ^ 2 ∂J) = k * l * t + ff k 2 * l * v + k * ff l 2 * u + ff k 2 * ff l 2 * t ^ 2 ∧
    (∫ w, A w.1 * B w ∂J) = ff k 3 * l * s * t + 2 * ff k 2 * l * v := by
  intro J p q s t u v
  have factor (g : (Fin k → α) → ℝ) (h : (Fin l → α) → ℝ) :
      (∫ w, g w.1 * h w.2 ∂J) = (∫ x, g x ∂draws μ k) * ∫ y, h y ∂draws ν l :=
    integral_prod_mul g h
  -- Independence separates the two histograms, but not two counts in the same histogram.
  have xy (i : α) := factor (fun x ↦ ff (H x i) 1) (fun y ↦ ff (H y i) 1)
  have xyxy (i j : α) := factor (fun x ↦ ff (H x i) 1 * ff (H x j) 1)
    (fun y ↦ ff (H y i) 1 * ff (H y j) 1)
  have xxy (i j : α) := factor (fun x ↦ ff (H x i) 2 * ff (H x j) 1) (fun y ↦ ff (H y j) 1)
  constructor
  · simp only [B, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), xy, single_average]
    simp only [ff_id, pow_one, t, p, q, mul_sum]; apply sum_congr rfl; intros; ring
  constructor
  · have e (w : (Fin k → α) × (Fin l → α)) : B w ^ 2 = ∑ i, ∑ j,
        (ff (H w.1 i) 1 * ff (H w.1 j) 1) * (ff (H w.2 i) 1 * ff (H w.2 j) 1) := by
      rw [B, sq, sum_mul_sum]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
    simp_rw [e, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), xyxy,
      (mixed μ k _ _).1, (mixed ν l _ _).1]
    rw [sum_kernel _ (ff k 2 * ff l 2) (fun i ↦ p i * q i) (fun i ↦ p i * q i)
      (fun i ↦ k * l * (p i * q i) + ff k 2 * l * (p i ^ 2 * q i) +
        k * ff l 2 * (p i * q i ^ 2)) (by
        intro i j; by_cases he : i = j
        · subst j; simp only [ite_true, p, q]; ring
        · simp only [ite_eq_right he, add_zero, p, q]; ring)]
    simp only [sum_add_distrib, ← mul_sum, t, u, v, sq]; ring
  · have e (w : (Fin k → α) × (Fin l → α)) : A w.1 * B w = ∑ i, ∑ j,
        (ff (H w.1 i) 2 * ff (H w.1 j) 1) * ff (H w.2 j) 1 := by
      rw [A, B, sum_mul_sum]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
    simp_rw [e, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), xxy,
      (mixed μ k _ _).2.1, single_average]
    rw [sum_kernel _ (ff k 3 * l) (fun i ↦ p i ^ 2) (fun i ↦ p i * q i)
      (fun i ↦ 2 * ff k 2 * l * (p i ^ 2 * q i)) (by
        intro i j; by_cases he : i = j
        · subst j; simp only [ite_true, p, q, ff_id, pow_one]; ring
        · simp only [ite_eq_right he, add_zero, p, q, ff_id, pow_one]; ring)]
    simp only [← mul_sum, s, t, v]; ring

end CollisionMoments

open CollisionMoments MeasureTheory Finset

/-- **Mean and variance of collision and cross-collision counts.** Take independent samples of
sizes $k,l$ on a finite set, the first i.i.d. with masses $p_a$ and the second i.i.d. with
masses $q_a$. Let $C$ count unordered equal pairs of positions in the first sample and $D$
count equal pairs with one position in each sample. Put $s=\sum_a p_a^2$,
$t_3=\sum_a p_a^3$, $t=\sum_a p_aq_a$, $u=\sum_a p_aq_a^2$, and $v=\sum_a p_a^2q_a$.
Then $E[C]=\binom{k}{2}s$ and
$\operatorname{Var}(C)=\binom{k}{2}(s-s^2)+k(k-1)(k-2)(t_3-s^2)$.
Also $E[D]=klt$,
$E[D^2]=klt+k(k-1)lv+kl(l-1)u+k(k-1)l(l-1)t^2$, and
$E[CD]=k(k-1)(k-2)lst/2+k(k-1)lv$.

Source: I. Diakonikolas, T. Gouleakis, J. Peebles and E. Price, *Collision-based Testers are
Optimal for Uniformity and Closeness*, [§2.1, Lemma 2 and proof of Lemma 3, pp. 4–5;
§3, p. 8](https://arxiv.org/pdf/1611.03579#page=4). Section 2.1 gives the mean and exact
variance of the within-sample count. Section 3 defines the cross-count for equal sample
sizes. The displayed cross- and mixed-moment identities for arbitrary $k,l$ are not stated
there and are proved here. -/
theorem collision_count_moments {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k l : ℕ) :
    let X := Measure.pi (fun _ : Fin k ↦ μ)
    let Y := Measure.pi (fun _ : Fin l ↦ ν)
    let N := fun {m : ℕ} (x : Fin m → α) (a : α) ↦ #{i | x i = a}
    let C := fun x : Fin k → α ↦ ∑ a, ((N x a).choose 2 : ℝ)
    let D := fun z : (Fin k → α) × (Fin l → α) ↦ ∑ a, (N z.1 a : ℝ) * N z.2 a
    let p := fun a ↦ μ.real {a}
    let q := fun a ↦ ν.real {a}
    let s := ∑ a, p a ^ 2
    let t₃ := ∑ a, p a ^ 3
    let t := ∑ a, p a * q a
    let u := ∑ a, p a * q a ^ 2
    let v := ∑ a, p a ^ 2 * q a
    (∫ x, C x ∂X) = k.choose 2 * s ∧
    Var[C; X] = k.choose 2 * (s - s ^ 2) + k * (k - 1 : ℝ) * (k - 2 : ℝ) * (t₃ - s ^ 2) ∧
    (∫ z, D z ∂X.prod Y) = (k : ℝ) * l * t ∧
    (∫ z, D z ^ 2 ∂X.prod Y) =
      (k : ℝ) * l * t + k * (k - 1 : ℝ) * l * v + k * l * (l - 1 : ℝ) * u +
      k * (k - 1 : ℝ) * l * (l - 1 : ℝ) * t ^ 2 ∧
    (∫ z, C z.1 * D z ∂X.prod Y) =
      k * (k - 1 : ℝ) * (k - 2 : ℝ) * l * s * t / 2 + k * (k - 1 : ℝ) * l * v := by
  intro X Y N C D p q s t₃ t u v
  have c (x) : C x = A x / 2 := by
    simp only [C, N, A, H, sum_div, Nat.cast_choose_two, ff, Nat.cast_descFactorial_two]
  have d (z) : D z = B z := by simp only [D, N, B, H, ff_id]
  obtain ⟨m, m₂⟩ := self_moments μ k
  obtain ⟨mD, mD₂, mCD⟩ := cross_moments μ ν k l
  change (∫ x, A x ∂X) = ff k 2 * s at m
  change (∫ x, A x ^ 2 ∂X) = ff k 4 * s ^ 2 + 4 * ff k 3 * t₃ + 2 * ff k 2 * s at m₂
  change (∫ z, B z ^ 2 ∂X.prod Y) =
    (k : ℝ) * l * t + ff k 2 * l * v + k * ff l 2 * u + ff k 2 * ff l 2 * t ^ 2 at mD₂
  change (∫ z, A z.1 * B z ∂X.prod Y) = ff k 3 * l * s * t + 2 * ff k 2 * l * v at mCD
  have f2 (n) : ff n 2 = (n : ℝ) * (n - 1 : ℝ) := Nat.cast_descFactorial_two ℝ n
  have f3 (n) := ff_succ n 2
  have f4 (n) := ff_succ n 3
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at f3 f4
  have mean : (∫ x, C x ∂X) = k.choose 2 * s := by
    simp only [c, integral_div, m, f2, Nat.cast_choose_two]; ring
  refine ⟨mean, ?_, ?_, ?_, ?_⟩
  · have hC : MemLp C 2 X := (memLp_two_iff_integrable_sq
      (measurable_of_countable C).aestronglyMeasurable).mpr .of_finite
    rw [variance_eq_sub hC, mean]
    simp only [Pi.pow_apply, c, div_pow, integral_div, m₂, f4, f3, f2, Nat.cast_choose_two]; ring
  · simpa only [d] using mD
  · simpa only [d, f2, mul_assoc] using mD₂
  · simp only [c, d, div_mul_eq_mul_div, integral_div, mCD, f3, f2]; ring

end ProbabilityTheory
