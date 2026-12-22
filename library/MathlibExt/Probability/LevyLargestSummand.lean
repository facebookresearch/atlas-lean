/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

/-!
# Lévy's inequality for the largest summand

Let `X 0, …, X (n - 1)` be independent real random variables, each symmetric (`X i` and `-X i`
have the same law), and let `S` be their sum. Independence already makes the measure a probability
measure (`iIndepFun.isProbabilityMeasure`), so this is not assumed separately. The probability
that some summand exceeds `t` in absolute value is at most twice the probability that the sum
does:

  `P(∃ i, t < |X i|) ≤ 2 P(t < |S|)`,

and the same holds with `≤` in place of `<` on both sides
(`measureReal_exists_lt_abs_le_two_mul`). No moment is assumed. The factor `2` cannot be lowered:
for two independent fair signs and `0 ≤ t < 1` both sides equal `1`, as the tests check.

The proof works with the joint law, which independence makes the product of the laws of the
summands. Changing the signs of all coordinates but the `i`-th preserves that product, keeps the
event that `i` is the first index with `|X i|` above the level, and sends `S` to `2 X i - S`.
Since `|S| + |2 X i - S| ≥ 2 |X i|`, one of the two sums is above the level on that event.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace ProbabilityTheory

-- The level sets used below: a measurable set `T` of reals that is closed upwards, such as
-- `(t, ∞)` or `[t, ∞)`. For the product of symmetric laws, the probability that some coordinate
-- has absolute value in `T` is at most twice the probability that the sum does.
private theorem pi_exists_abs_mem_le_two_mul {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, (ν i).map Neg.neg = ν i) {T : Set ℝ}
    (hT : MeasurableSet T) (hup : ∀ a b, a ∈ T → a ≤ b → b ∈ T) :
    Measure.pi ν {x | ∃ i, |x i| ∈ T} ≤ 2 * Measure.pi ν {x | |∑ i, x i| ∈ T} := by
  classical
  set P := Measure.pi ν
  -- `A i`: the vectors whose first coordinate with absolute value in `T` is the `i`-th.
  set A : Fin n → Set (Fin n → ℝ) := fun i => {x | |x i| ∈ T ∧ ∀ j < i, |x j| ∉ T} with hA
  set B : Set (Fin n → ℝ) := {x | |∑ i, x i| ∈ T} with hB
  have habsm : ∀ i, Measurable fun x : Fin n → ℝ => |x i| := fun i =>
    continuous_abs.measurable.comp (measurable_pi_apply i)
  have hAm : ∀ i, MeasurableSet (A i) := by
    intro i
    have e : A i = (fun x : Fin n → ℝ => |x i|) ⁻¹' T ∩
        ⋂ j, ⋂ (_ : j < i), (fun x : Fin n → ℝ => |x j|) ⁻¹' Tᶜ := by
      ext x
      simp [hA]
    rw [e]
    exact (habsm i hT).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => habsm j hT.compl)
  have hBm : MeasurableSet B :=
    (continuous_abs.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)) hT
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨hi, hi'⟩ ⟨hj, hj'⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj' i h hi
    · exact hi' j h hj
  have hU : {x : Fin n → ℝ | ∃ i, |x i| ∈ T} = ⋃ i, A i := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      set s := Finset.univ.filter fun j => |x j| ∈ T
      have hs : s.Nonempty := ⟨i, by simp [s, hi]⟩
      refine ⟨s.min' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2, fun j hj hjT => ?_⟩
      exact absurd (s.min'_le j (by simp [s, hjT])) (not_le.mpr hj)
    · rintro ⟨i, hi, -⟩
      exact ⟨i, hi⟩
  -- Changing the signs of all coordinates but the `i`-th preserves the product law.
  have hflip : ∀ i, MeasurePreserving (fun (x : Fin n → ℝ) j => if j = i then x j else -x j)
      P P := by
    intro i
    refine measurePreserving_pi ν ν (f := fun j y => if j = i then y else -y) fun j => ?_
    by_cases hj : j = i
    · simp only [hj, ite_true]
      exact MeasurePreserving.id _
    · simpa [hj] using (⟨measurable_neg, hν j⟩ : MeasurePreserving Neg.neg (ν j) (ν j))
  -- On `A i`, the sum or the sum after the sign change has absolute value in `T`.
  have hkey : ∀ i, A i ⊆ (A i ∩ B) ∪
      (fun (x : Fin n → ℝ) j => if j = i then x j else -x j) ⁻¹' (A i ∩ B) := by
    intro i x hx
    have habs : ∀ j, |(if j = i then x j else -x j)| = |x j| := fun j => by
      split_ifs <;> simp
    have hsum : ∑ j, (if j = i then x j else -x j) = 2 * x i - ∑ j, x j := by
      have e : ∀ j, (if j = i then x j else -x j) = -x j + (if j = i then 2 * x j else 0) :=
        fun j => by split_ifs <;> ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      ring
    by_cases hS : |∑ j, x j| ∈ T
    · exact Or.inl ⟨hx, hS⟩
    · refine Or.inr ⟨⟨by simpa [habs i] using hx.1, fun j hj => ?_⟩, ?_⟩
      · simpa [habs j] using hx.2 j hj
      change |∑ j, (if j = i then x j else -x j)| ∈ T
      rw [hsum]
      have h2 : 2 * |x i| ≤ |∑ j, x j| + |2 * x i - ∑ j, x j| := by
        calc 2 * |x i| = |∑ j, x j + (2 * x i - ∑ j, x j)| := by
              rw [add_sub_cancel, abs_mul, abs_two]
          _ ≤ _ := abs_add_le _ _
      rcases le_total (|∑ j, x j|) (|2 * x i - ∑ j, x j|) with h | h
      · exact hup _ _ hx.1 (by linarith)
      · exact absurd (hup _ _ hx.1 (by linarith)) hS
  have hstep : ∀ i, P (A i) ≤ 2 * P (A i ∩ B) := by
    intro i
    calc P (A i) ≤ P ((A i ∩ B) ∪
          (fun (x : Fin n → ℝ) j => if j = i then x j else -x j) ⁻¹' (A i ∩ B)) :=
          measure_mono (hkey i)
      _ ≤ P (A i ∩ B) +
          P ((fun (x : Fin n → ℝ) j => if j = i then x j else -x j) ⁻¹' (A i ∩ B)) :=
          measure_union_le _ _
      _ = 2 * P (A i ∩ B) := by
          rw [(hflip i).measure_preimage ((hAm i).inter hBm).nullMeasurableSet, two_mul]
  calc P {x | ∃ i, |x i| ∈ T} = ∑ i, P (A i) := by
        rw [hU, measure_iUnion hdisj hAm, tsum_fintype]
    _ ≤ ∑ i, 2 * P (A i ∩ B) := Finset.sum_le_sum fun i _ => hstep i
    _ = 2 * P (⋃ i, A i ∩ B) := by
        rw [← Finset.mul_sum, measure_iUnion (fun i j hij => (hdisj hij).mono
          Set.inter_subset_left Set.inter_subset_left) (fun i => (hAm i).inter hBm),
          tsum_fintype]
    _ ≤ 2 * P B := by
        gcongr
        exact Set.iUnion_subset fun i => Set.inter_subset_right

/-- **Lévy's inequality for the largest summand.** Let $X_0, \dots, X_{n-1}$ be real random
variables that are independent under a measure $\Pr$, which makes $\Pr$ a probability measure. Let
each $X_i$ be symmetric, that is, $X_i$ and $-X_i$ have the same law, and let
$S = X_0 + \dots + X_{n-1}$. Then for every real $t$,
$$\Pr\big(\max_i \lvert X_i \rvert > t\big) \le 2 \Pr\big(\lvert S \rvert > t\big)
\quad\text{and}\quad
\Pr\big(\max_i \lvert X_i \rvert \ge t\big) \le 2 \Pr\big(\lvert S \rvert \ge t\big).$$
For $n = 0$ both left-hand sides are $0$.

Source: derived here. -/
theorem measureReal_exists_lt_abs_le_two_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hsymm : ∀ i, IdentDistrib (X i) (fun ω => -X i ω) μ μ) (t : ℝ) :
    μ.real {ω | ∃ i, t < |X i ω|} ≤ 2 * μ.real {ω | t < |∑ i, X i ω|} ∧
      μ.real {ω | ∃ i, t ≤ |X i ω|} ≤ 2 * μ.real {ω | t ≤ |∑ i, X i ω|} := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have key : ∀ T : Set ℝ, MeasurableSet T → (∀ a b, a ∈ T → a ≤ b → b ∈ T) →
      μ.real {ω | ∃ i, |X i ω| ∈ T} ≤ 2 * μ.real {ω | |∑ i, X i ω| ∈ T} := by
    intro T hT hup
    have : ∀ i, IsProbabilityMeasure (μ.map (X i)) := fun i =>
      (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).2 inferInstance
    have hY : Measurable fun ω (i : Fin n) => X i ω := Measurable.of_eval hX
    have hmap : μ.map (fun ω i => X i ω) = Measure.pi fun i => μ.map (X i) :=
      (iIndepFun_iff_map_fun_eq_pi_map fun i => (hX i).aemeasurable).1 hind
    have hν : ∀ i, (μ.map (X i)).map Neg.neg = μ.map (X i) := by
      intro i
      rw [Measure.map_map measurable_neg (hX i)]
      exact (hsymm i).map_eq.symm
    have hE : MeasurableSet {x : Fin n → ℝ | ∃ i, |x i| ∈ T} := by
      simp only [Set.ofPred_exists]
      exact MeasurableSet.iUnion fun i =>
        (continuous_abs.measurable.comp (measurable_pi_apply i)) hT
    have hB : MeasurableSet {x : Fin n → ℝ | |∑ i, x i| ∈ T} :=
      (continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun i _ =>
        measurable_pi_apply i)) hT
    have h1 : μ {ω | ∃ i, |X i ω| ∈ T} =
        Measure.pi (fun i => μ.map (X i)) {x | ∃ i, |x i| ∈ T} := by
      rw [← hmap, Measure.map_apply hY hE]
      rfl
    have h2 : μ {ω | |∑ i, X i ω| ∈ T} =
        Measure.pi (fun i => μ.map (X i)) {x | |∑ i, x i| ∈ T} := by
      rw [← hmap, Measure.map_apply hY hB]
      rfl
    have h := pi_exists_abs_mem_le_two_mul _ hν hT hup
    rw [← h1, ← h2] at h
    rw [measureReal_def, measureReal_def]
    calc (μ {ω | ∃ i, |X i ω| ∈ T}).toReal ≤ (2 * μ {ω | |∑ i, X i ω| ∈ T}).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _)) h
      _ = 2 * (μ {ω | |∑ i, X i ω| ∈ T}).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  exact ⟨key (Set.Ioi t) measurableSet_Ioi fun a b ha hab => lt_of_lt_of_le ha hab,
    key (Set.Ici t) measurableSet_Ici fun a b ha hab => le_trans ha hab⟩

end ProbabilityTheory
