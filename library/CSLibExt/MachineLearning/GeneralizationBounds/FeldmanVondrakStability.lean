/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.Stability
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Piecewise
import MathlibExt.Analysis.Fourier.BooleanCube
import MathlibExt.Probability.Combinatorics.FairRandomSubset
import MathlibExt.Probability.Concentration.McDiarmidPi

/-!
# High-probability generalization from uniform stability

For a uniformly stable learner with jointly measurable loss in `[0, 1]`, the Feldman–Vondrák
bound controls the absolute generalization gap on a nonempty i.i.d. sample at every confidence
`δ ∈ (0, 1)`.

## References

* [V. Feldman and J. Vondrák, *High Probability Generalization Bounds for Uniformly Stable
  Algorithms with Nearly Optimal Rate* (Theorem 1.1 and §3)][feldmanVondrak2019stability]
* [O. Bousquet, Y. Klochkov and N. Zhivotovskiy, *Sharper Bounds for Uniformly Stable Algorithms*
  (§§2.1 and 3.1)][bousquetKlochkovZhivotovskiy2020sharper]
-/

open MeasureTheory ProbabilityTheory Real
open BooleanCube (BoolCube cubeVal)
open MathlibExt.Probability.Combinatorics.RandomSubset (fairLaw)

namespace CSLibExt.MachineLearning.GeneralizationBounds

private noncomputable abbrev sampleLaw {n : ℕ} {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) :=
  Measure.pi fun _ : Fin n => ν

private lemma mix_preserving {n : ℕ} {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] (s : Finset (Fin n)) :
    MeasurePreserving (fun p : (Fin n → Z) × (Fin n → Z) =>
      (s.piecewise p.1 p.2, s.piecewise p.2 p.1)) ((sampleLaw ν).prod (sampleLaw ν))
      ((sampleLaw ν).prod (sampleLaw ν)) := by
  have he := measurePreserving_arrowProdEquivProdArrow Z Z (Fin n) (fun _ => ν) (fun _ => ν)
  let t (i : Fin n) : Z × Z → Z × Z := if i ∈ s then id else Prod.swap
  have ht (i) : MeasurePreserving (t i) (ν.prod ν) (ν.prod ν) := by
    by_cases hi : i ∈ s
    · simpa [t, hi] using MeasurePreserving.id (ν.prod ν)
    · simpa [t, hi] using (Measure.measurePreserving_swap (μ := ν) (ν := ν))
  convert he.comp ((measurePreserving_pi _ _ ht).comp he.symm) using 1
  funext p
  apply Prod.ext <;> funext i <;> by_cases hi : i ∈ s <;>
    simp [Finset.piecewise, t, hi, Function.comp_def, MeasurableEquiv.arrowProdEquivProdArrow]

private lemma prod_real_le_of_sections {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set (X × Y)} (hs : MeasurableSet s) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x, ν.real (Prod.mk x ⁻¹' s) ≤ d) : (μ.prod ν).real s ≤ d := by
  apply ENNReal.toReal_le_of_le_ofReal hd
  rw [Measure.prod_apply hs]
  calc _ ≤ ∫⁻ _, ENNReal.ofReal d ∂μ := lintegral_mono fun x => by
          simpa [Measure.real] using ENNReal.ofReal_le_ofReal (h x)
       _ = _ := by simp

private noncomputable abbrev coin :=
  bernoulliMeasure true false (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval)

private lemma resample_le {n : ℕ} (s : Finset (Fin n)) (E : Set (BoolCube n)) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x, (fairLaw (Fin n)).real {y | s.piecewise y x ∈ E} ≤ d) :
    (fairLaw (Fin n)).real E ≤ d := by
  let P := fairLaw (Fin n)
  have hp : MeasurePreserving (fun p : BoolCube n × BoolCube n => s.piecewise p.2 p.1)
      (P.prod P) P :=
    measurePreserving_snd.comp (mix_preserving coin s)
  change P.real E ≤ d
  rw [← hp.map_eq, map_measureReal_apply hp.measurable (Set.Finite.measurableSet (Set.toFinite _))]
  exact prod_real_le_of_sections P P (Set.Finite.measurableSet (Set.toFinite _)) hd h

-- Average over fresh signs on the block, keeping its complement fixed.
private noncomputable def avg {n : ℕ} (s : Finset (Fin n)) (f : BoolCube n → ℝ) (x : BoolCube n) :=
  ∫ a, f (s.piecewise a x) ∂fairLaw (Fin n)

private lemma avg_ignores {n : ℕ} (s : Finset (Fin n)) (f : BoolCube n → ℝ) {x y : BoolCube n}
    (h : ∀ i ∉ s, x i = y i) : avg s f x = avg s f y := by
  unfold avg
  exact integral_congr_ae (.of_forall fun _ => congrArg f
    (s.piecewise_congr (fun _ _ => rfl) h))

private lemma avg_nested {n : ℕ} {t s : Finset (Fin n)} (ht : t ⊆ s) (f : BoolCube n → ℝ)
    (x : BoolCube n) : (∫ b, avg t f (s.piecewise b x) ∂fairLaw (Fin n)) = avg s f x := by
  let P := fairLaw (Fin n)
  have hp : MeasurePreserving (fun p : BoolCube n × BoolCube n => t.piecewise p.2 p.1)
      (P.prod P) P :=
    measurePreserving_snd.comp (mix_preserving coin t)
  let g (b : BoolCube n) := f (s.piecewise b x)
  have hh : ∀ a b, t.piecewise a (s.piecewise b x) = s.piecewise (t.piecewise a b) x := by
    intro a b; funext i
    by_cases h : i ∈ t
    · simp [Finset.piecewise, h, ht h]
    · simp [Finset.piecewise, h]
  unfold avg
  simp_rw [hh]
  calc
    _ = ∫ p, g (t.piecewise p.2 p.1) ∂P.prod P := (integral_prod _ Integrable.of_finite).symm
    _ = ∫ b, g b ∂P := by
      conv_rhs => rw [← hp.map_eq]
      exact (integral_map hp.measurable.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable).symm

-- Localize the variance proxy to the coordinates on which the function depends.
private lemma cube_tail {n : ℕ} (s : Finset (Fin n)) (f : BoolCube n → ℝ) {B q : ℝ}
    (hB : 0 ≤ B) (hq : 0 ≤ q)
    (h : ∀ x i b, |f (Function.update x i b) - f x| ≤ if i ∈ s then B else 0) :
    (fairLaw (Fin n)).real {x | B * √(s.card * q) < |f x - ∫ y, f y ∂fairLaw (Fin n)|} ≤
      2 * exp (-q) := by
  let c (i : Fin n) : NNReal := if i ∈ s then ⟨B, hB⟩ else 0
  have co (i) : (c i : ℝ) = if i ∈ s then B else 0 := by by_cases h : i ∈ s <;> simp [c, h]; rfl
  have hc (x i b) : |f (Function.update x i b) - f x| ≤ (c i : ℝ) := by rw [co]; exact h x i b
  have co2 (i) : (c i : ℝ) ^ 2 = if i ∈ s then B ^ 2 else 0 := by
    by_cases hi : i ∈ s <;> simp [co, hi]
  have hsum : ∑ i, (c i : ℝ) ^ 2 = s.card * B ^ 2 := by simp [co2, Finset.sum_ite_mem]
  let m := ∫ y, f y ∂fairLaw (Fin n)
  let T := B * √(s.card * q)
  rcases eq_or_ne (s.card * B ^ 2 : ℝ) 0 with hz | hz
  · have hconst (x y : BoolCube n) : f x = f y := by
      have hg := abs_sub_le_sum_of_bounded_differences hc x y
      have hu : (s.card : ℝ) * B = 0 := by rcases mul_eq_zero.mp hz with h | h <;> simp_all
      simpa [co, Finset.sum_ite_mem, hu, sub_eq_zero] using hg
    have hmean (x) : (∫ y, f y ∂fairLaw (Fin n)) = f x := by simp [fun y => hconst y x]
    have hempty : {x | T < |f x - ∫ y, f y ∂fairLaw (Fin n)|} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, hmean x, sub_self, abs_zero, Set.mem_empty_iff_false,
        iff_false, not_lt]; exact mul_nonneg hB (sqrt_nonneg _)
    change (fairLaw (Fin n)).real {x | T < _} ≤ _
    rw [hempty, measureReal_empty]; positivity
  have hc' : 0 < (s.card * B ^ 2 : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hz)
  have ht : 0 ≤ T := mul_nonneg hB (sqrt_nonneg _)
  have hex : exp (-2 * T ^ 2 / ∑ i, (c i : ℝ) ^ 2) ≤ exp (-q) := by
    apply exp_le_exp.mpr
    rw [hsum, div_le_iff₀ hc', show T ^ 2 = B ^ 2 * (s.card * q) by
      rw [show T = _ from rfl, mul_pow, sq_sqrt (by positivity)]]
    nlinarith [mul_nonneg hc'.le hq]
  have hu := (measureReal_sub_integral_ge_le_of_bounded_differences (μ := fun _ => coin)
    Measurable.of_discrete hc ht).trans hex
  have hl := (measureReal_integral_sub_ge_le_of_bounded_differences (μ := fun _ => coin)
    Measurable.of_discrete hc ht).trans hex
  have hsub : {x | T < |f x - m|} ⊆ {x | T ≤ f x - m} ∪ {x | T ≤ m - f x} := by
    intro x hx
    change T < |f x - m| at hx
    change T ≤ f x - m ∨ T ≤ m - f x
    rcases lt_abs.mp hx with hh | hh <;> grind
  change (fairLaw (Fin n)).real {x | T < |f x - m|} ≤ _
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by
    change (fairLaw (Fin n)).real {x | T ≤ f x - m} ≤ _ at hu
    change (fairLaw (Fin n)).real {x | T ≤ m - f x} ≤ _ at hl
    linarith))

private def Sensitive {n : ℕ} (f : BoolCube n → ℝ) (B : ℝ) : Prop :=
  ∀ (i : Fin n) (x y : BoolCube n), (∀ j ≠ i, x j = y j) → |f x - f y| ≤ B

private lemma avg_sensitive {n : ℕ} {f : BoolCube n → ℝ} {B : ℝ} (hf : Sensitive f B)
    (t : Finset (Fin n)) : Sensitive (avg t f) B := by
  intro i x y hxy
  unfold avg
  rw [← integral_sub Integrable.of_finite Integrable.of_finite]
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := fairLaw (Fin n))
    (Filter.Eventually.of_forall fun a => (Real.norm_eq_abs _).trans_le
      (hf i (t.piecewise a x) (t.piecewise a y) fun j hj => by simp [Finset.piecewise, hxy j hj]))

private lemma avg_increment {n : ℕ} {f : BoolCube n → ℝ} {s t : Finset (Fin n)}
    (ht : t ⊆ s) {B q : ℝ} (hB : 0 ≤ B) (hq : 0 ≤ q) (hf : Sensitive f B) :
    (fairLaw (Fin n)).real {x | B * √(s.card * q) < |avg t f x - avg s f x|} ≤ 2 * exp (-q) := by
  apply resample_le s _ (by positivity)
  intro x
  let g := fun b => avg t f (s.piecewise b x)
  have hc (e i b) : |g (Function.update e i b) - g e| ≤ if i ∈ s then B else 0 := by
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi]
      exact avg_sensitive hf t i _ _ fun j hj => by
        simp [Finset.piecewise, Function.update_of_ne hj]
    · have hh : s.piecewise (Function.update e i b) x = s.piecewise e x := by
        funext j
        rcases eq_or_ne j i with rfl | hj <;> simp_all [Finset.piecewise, Function.update_of_ne]
      simp [g, hi, hh]
  have htail := cube_tail s g hB hq hc
  have he (e : BoolCube n) : avg s f (s.piecewise e x) = avg s f x :=
    avg_ignores _ _ fun i hi => by simp [Finset.piecewise, hi]
  simpa only [g, avg_nested ht, Set.mem_ofPred_eq, he] using htail

private lemma sign_sum_tail {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℝ) {B q : ℝ}
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hv : ∀ i ∈ s, |v i| ≤ B) :
    (fairLaw (Fin n)).real {e | 2 * B * √(s.card * q) < |∑ i ∈ s, cubeVal (e i) * v i|} ≤
      2 * exp (-q) := by
  let f (e : BoolCube n) := ∑ i ∈ s, cubeVal (e i) * v i
  have hc (x i b) : |f (Function.update x i b) - f x| ≤ if i ∈ s then 2 * B else 0 := by
    simp only [f, ← Finset.sum_sub_distrib, ← sub_mul]
    have hz (j : Fin n) (hj : j ≠ i) :
        (cubeVal (Function.update x i b j) - cubeVal (x j)) * v j = 0 := by
      simp [Function.update_of_ne hj]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => hz j hj), Function.update_self,
        ite_eq_left hi, abs_mul]
      apply mul_le_mul _ (hv i hi) (abs_nonneg _) (by norm_num)
      cases b <;> cases x i <;> norm_num
    · rw [Finset.sum_eq_zero fun j hj => hz j (ne_of_mem_of_not_mem hj hi)]; simp [hi]
  have hz (i : Fin n) : ∫ e : BoolCube n, cubeVal (e i) ∂fairLaw (Fin n) = 0 := by
    have h := measurePreserving_eval (fun _ : Fin n => coin) i
    calc _ = ∫ b, cubeVal b ∂coin := by
            conv_rhs => rw [← h.map_eq]
            exact (integral_map h.measurable.aemeasurable
              Measurable.of_discrete.aestronglyMeasurable).symm
         _ = 0 := by rw [integral_bernoulliMeasure]; norm_num
  have hmean : (∫ e, f e ∂fairLaw (Fin n)) = 0 := by
    simp [f, integral_finsetSum _ fun _ _ => Integrable.of_finite, integral_mul_const, hz]
  simpa only [hmean, sub_zero, f] using cube_tail s f (by positivity : 0 ≤ 2 * B) hq hc

-- On a child block the weights are fixed once its complement is given. Bound the chance
-- of a large weight first, then apply the sign-sum bound on the remaining event.
private lemma signed_increment {n : ℕ} (f : Fin n → BoolCube n → ℝ) {s t : Finset (Fin n)}
    (ht : t ⊆ s) {B q : ℝ} (hB : 0 ≤ B) (hq : 0 ≤ q) (hf : ∀ i, Sensitive (f i) B) :
    (fairLaw (Fin n)).real {x | 2 * B * s.card * q <
      |∑ i ∈ t, cubeVal (x i) * (avg t (f i) x - avg s (f i) x)|} ≤ (n + 1) * (2 * exp (-q)) := by
  let R := B * √(s.card * q)
  let g (i : Fin n) (x : BoolCube n) := avg t (f i) x - avg s (f i) x
  let bad (i : Fin n) := {x : BoolCube n | R < |g i x|}
  let E := {x : BoolCube n | 2 * B * s.card * q < |∑ i ∈ t, cubeVal (x i) * g i x|}
  have hg (i) (x y : BoolCube n) : g i (t.piecewise y x) = g i x := by
    dsimp only [g]
    rw [avg_ignores t (f i) (x := t.piecewise y x) (y := x)
        (fun j hj => by simp [Finset.piecewise, hj]),
      avg_ignores s (f i) (x := t.piecewise y x) (y := x)
        (fun j hj => by simp [Finset.piecewise, mt (@ht j) hj])]
  have hbad : (fairLaw (Fin n)).real (⋃ i, bad i) ≤ n * (2 * exp (-q)) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    simpa [bad, R, g] using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      avg_increment ht hB hq (hf i)
  have hgood : (fairLaw (Fin n)).real (E \ ⋃ i, bad i) ≤ 2 * exp (-q) := by
    apply resample_le t _ (by positivity)
    intro x
    by_cases hx : ∀ i, |g i x| ≤ R
    · have hR : 0 ≤ R := mul_nonneg hB (sqrt_nonneg _)
      refine (measureReal_mono ?_).trans (sign_sum_tail t (fun i => g i x) hR hq fun i _ => hx i)
      intro y hy
      have hw := hy.1
      change 2 * B * s.card * q <
        |∑ i ∈ t, cubeVal (t.piecewise y x i) * g i (t.piecewise y x)| at hw
      have heq : (∑ i ∈ t, cubeVal (t.piecewise y x i) * g i (t.piecewise y x)) =
          ∑ i ∈ t, cubeVal (y i) * g i x :=
        Finset.sum_congr rfl fun i hi => by simp [Finset.piecewise, hi, hg]
      rw [heq] at hw
      have hT : 2 * R * √(t.card * q) ≤ 2 * B * s.card * q := calc
        _ ≤ 2 * R * √(s.card * q) := by gcongr
        _ = _ := by dsimp [R]; nlinarith [sq_sqrt (by positivity : 0 ≤ (s.card : ℝ) * q)]
      exact hT.trans_lt hw
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      have hh : {y | t.piecewise y x ∈ E \ ⋃ i, bad i} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hy.2 (Set.mem_iUnion.mpr ⟨i, by change R < |g i (t.piecewise y x)|; rwa [hg]⟩)
      rw [hh, measureReal_empty]; positivity
  change (fairLaw (Fin n)).real E ≤ _
  have hu : E ⊆ (E \ ⋃ i, bad i) ∪ ⋃ i, bad i := by
    intro x hx
    by_cases h : x ∈ ⋃ i, bad i <;> simp_all
  exact (measureReal_mono hu).trans ((measureReal_union_le _ _).trans (by linarith))

private def Tail {X : Type*} [MeasurableSpace X] (P : Measure X) (f : X → ℝ) (a b : ℝ) :=
  P.real {x | a < |f x|} ≤ b

private lemma tail_add {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {f g h : X → ℝ} {a b c d : ℝ} (hf : Tail P f a b) (hg : Tail P g c d)
    (he : ∀ x, h x = f x + g x) : Tail P h (a + c) (b + d) := by
  unfold Tail at *
  apply (measureReal_mono (μ := P) (s₂ := {x | a < |f x|} ∪ {x | c < |g x|}) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add hf hg))
  intro x hx
  change a + c < |h x| at hx
  rw [he] at hx
  change a < |f x| ∨ c < |g x|
  by_contra! hh
  linarith [abs_add_le (f x) (g x)]

private noncomputable def blockSum {n : ℕ} (t s : Finset (Fin n))
    (f : Fin n → BoolCube n → ℝ) (x : BoolCube n) :=
  ∑ i ∈ t, cubeVal (x i) * (f i x - avg s (f i) x)

private lemma leaf_bound {n : ℕ} {s : Finset (Fin n)} (hs : s.card ≤ 1) (f : Fin n → BoolCube n → ℝ)
    {B : ℝ} (hf : ∀ i, Sensitive (f i) B) (x : BoolCube n) : |blockSum s s f x| ≤ s.card * B := by
  have h := Finset.card_le_one.mp hs
  by_cases he : s = ∅
  · simp [he, blockSum]
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have hs' : s = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => h j hj i hi⟩
  subst s
  have hh (a : BoolCube n) : |f i x - f i (Finset.piecewise {i} a x)| ≤ B :=
    hf i i _ _ fun j hj => by simp [Finset.piecewise, hj]
  have hv := norm_integral_le_of_norm_le_const (μ := fairLaw (Fin n))
    (Filter.Eventually.of_forall fun a => (Real.norm_eq_abs _).trans_le (hh a))
  rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
    one_smul, Real.norm_eq_abs] at hv
  have hsgn : |cubeVal (x i)| = 1 := by cases x i <;> norm_num
  simpa only [blockSum, Finset.sum_singleton, abs_mul, hsgn,
    Finset.card_singleton, Nat.cast_one, one_mul, mul_one, avg] using hv

-- Split a block into two children. Their centered sums recurse, and replacing each child
-- average by the parent average costs one signed increment per child.
private lemma block_bound {n : ℕ} (f : Fin n → BoolCube n → ℝ) {B q : ℝ} (hB : 0 ≤ B)
    (hq : 0 ≤ q) (hf : ∀ i, Sensitive (f i) B) (k : ℕ) (s : Finset (Fin n))
    (hs : s.card ≤ 2 ^ k) :
    Tail (fairLaw (Fin n)) (blockSum s s f) (s.card * B * (1 + 4 * k * q))
      (4 ^ k * ((n + 1) * (2 * exp (-q)))) := by
  induction k generalizing s with
  | zero =>
    have he : {x | s.card * B * (1 + 4 * (0 : ℕ) * q) < |blockSum s s f x|} = ∅ := by
      ext x; simp [not_lt.mpr (leaf_bound (by simpa using hs) f hf x)]
    unfold Tail; rw [he, measureReal_empty]; positivity
  | succ k ih =>
    let K := (2 : ℕ) ^ k
    obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq (s := s) (min_le_left s.card K)
    let u := s \ t
    have hu : u ⊆ s := Finset.sdiff_subset
    have hc : u.card + t.card = s.card := Finset.card_sdiff_add_card_eq_card ht
    have hsK : s.card ≤ 2 * K := by simpa [K, pow_succ, mul_comm] using hs
    have hKt : t.card ≤ K := by omega
    have hKu : u.card ≤ K := by omega
    let e := ((n : ℝ) + 1) * (2 * exp (-q))
    let r := B * (1 + 4 * k * q)
    let w := 2 * B * s.card * q
    have child (v : Finset (Fin n)) (hv : v ⊆ s) (hK : v.card ≤ K) :
        Tail (fairLaw (Fin n)) (blockSum v s f) (v.card * r + w) (4 ^ k * e + e) := by
      rw [show (v.card : ℝ) * r = v.card * B * (1 + 4 * k * q) by dsimp [r]; ring]
      apply tail_add (ih v hK) (signed_increment f hv hB hq hf)
      intro x
      rw [blockSum, blockSum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hh := tail_add (child t ht hKt) (child u hu hKu) (h := blockSum s s f) (by
      intro x; unfold blockSum
      exact (Finset.sum_sdiff ht (f := fun i => cubeVal (x i) * (f i x - avg s (f i) x))).symm.trans
        (add_comm _ _))
    have hcR : (u.card : ℝ) + t.card = s.card := by exact_mod_cast hc
    have hR : t.card * r + w + (u.card * r + w) = s.card * B * (1 + 4 * (k + 1 : ℕ) * q) := by
      dsimp [r, w]; push_cast; linear_combination (B * (1 + 4 * k * q)) * hcR
    rw [hR] at hh
    refine le_trans hh ?_
    change 4 ^ k * e + e + (4 ^ k * e + e) ≤ 4 ^ (k + 1) * e
    have he : 0 ≤ e := by dsimp [e]; positivity
    have hpow : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ]; nlinarith [mul_nonneg (sub_nonneg.mpr hpow) he]

-- The full-block averages are deterministic, so their sign sum costs only the sampling term.
private lemma signed_bound {n : ℕ} (f : Fin n → BoolCube n → ℝ) {B q p : ℝ}
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hp : 0 ≤ p) (hf : ∀ i, Sensitive (f i) B)
    (hb : ∀ i x, |f i x| ≤ 1) :
    Tail (fairLaw (Fin n)) (fun x => ∑ i, cubeVal (x i) * f i x)
      (n * B * (1 + 4 * Nat.clog 2 n * q) + 2 * √(n * p))
      (4 ^ (Nat.clog 2 n) * ((n + 1) * (2 * exp (-q))) + 2 * exp (-p)) := by
  let v i := ∫ y, f i y ∂fairLaw (Fin n)
  have hv (i) : |v i| ≤ 1 := by
    simpa [v, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := fairLaw (Fin n))
      (Filter.Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hb i y))
  have h := block_bound f hB hq hf (Nat.clog 2 n) Finset.univ
    (by simpa using Nat.le_pow_clog (by decide : 1 < 2) n)
  have h' := sign_sum_tail Finset.univ v (by norm_num) hp (fun i _ => hv i)
  simp only [Finset.card_univ, Fintype.card_fin, mul_one] at h h'
  apply tail_add h h'
  intro x; unfold blockSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  have hm : avg Finset.univ (f i) x = v i := by simp [avg, v]
  rw [hm]; ring

private lemma randomization_tail {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (T : Y → X → X) (hT : ∀ e, MeasurePreserving (T e) P P) (E : Set X) (hE : MeasurableSet E)
    (hm : Measurable fun p : X × Y => T p.2 p.1) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x, Q.real {e | T e x ∈ E} ≤ d) : P.real E ≤ d := by
  let F := (fun p : X × Y => T p.2 p.1) ⁻¹' E
  have hF : MeasurableSet F := hm hE
  have hprod : (P.prod Q) F = P E := by
    rw [Measure.prod_apply_symm hF]
    have hh e : P ((fun x => (x, e)) ⁻¹' F) = P E := (hT e).measure_preimage hE.nullMeasurableSet
    simp only [hh, lintegral_const, measure_univ, mul_one]
  change (P E).toReal ≤ d
  rw [← hprod]
  exact prod_real_le_of_sections P Q hF hd h

-- Randomly swap the two samples coordinate by coordinate. Each resulting loss contrast
-- has magnitude at most one and changes by at most twice the stability parameter per swap.
private lemma two_samples {n : ℕ} {Z H : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] (L : H → Z → ℝ) (A : (Fin n → Z) → H) {γ q p : ℝ}
    (hγ : 0 ≤ γ) (hq : 0 ≤ q) (hp : 0 ≤ p) (hstab : IsUniformlyStable L A γ)
    (hm : Measurable fun w : (Fin n → Z) × Z => L (A w.1) w.2)
    (hb : ∀ x z, L (A x) z ∈ Set.Icc 0 1) :
    Tail ((sampleLaw ν).prod (sampleLaw ν))
      (fun w => ∑ i, (L (A w.1) (w.2 i) - L (A w.1) (w.1 i)))
      (n * (2 * γ) * (1 + 4 * Nat.clog 2 n * q) + 2 * √(n * p))
      (4 ^ (Nat.clog 2 n) * ((n + 1) * (2 * exp (-q))) + 2 * exp (-p)) := by
  let mask (e : BoolCube n) := Finset.univ.filter fun i => e i = true
  let T (e : BoolCube n) (w : (Fin n → Z) × (Fin n → Z)) :=
    ((mask e).piecewise w.1 w.2, (mask e).piecewise w.2 w.1)
  have hT (e) : MeasurePreserving (T e) ((sampleLaw ν).prod (sampleLaw ν))
      ((sampleLaw ν).prod (sampleLaw ν)) := mix_preserving ν (mask e)
  have hTm : Measurable fun w : ((Fin n → Z) × (Fin n → Z)) × BoolCube n => T w.2 w.1 := by
    apply measurable_from_prod_countable_left
    exact fun e => (hT e).measurable
  have hsum : Measurable fun w : (Fin n → Z) × (Fin n → Z) =>
      ∑ i, (L (A w.1) (w.2 i) - L (A w.1) (w.1 i)) :=
    Finset.measurable_sum _ fun i _ =>
      (hm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).sub
        (hm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_fst)))
  apply randomization_tail _ (fairLaw (Fin n)) T hT _ (measurableSet_lt measurable_const
    (continuous_abs.measurable.comp hsum)) hTm (by positivity)
  rintro ⟨S, U⟩
  let train e := (mask e).piecewise S U
  let f (i : Fin n) (e : BoolCube n) := L (A (train e)) (U i) - L (A (train e)) (S i)
  have hsen (i) : Sensitive (f i) (2 * γ) := by
    intro j x y hxy
    have hsame (j' : Fin n) (hne : j' ≠ j) : train x j' = train y j' := by
      simp [train, Finset.piecewise, mask, hxy j' hne]
    have hu : Function.update (train x) j (train y j) = train y := by
      funext l; by_cases hl : l = j <;> simp_all [Function.update_of_ne]
    have hu' : Function.update (train y) j (train x j) = train x := by
      funext l; by_cases hl : l = j <;> simp_all [Function.update_of_ne]
    have h1 z := hstab (train x) j (train y j) z
    have h2 z := hstab (train y) j (train x j) z
    simp_rw [hu] at h1; simp_rw [hu'] at h2
    dsimp only [f]; rw [abs_le]; constructor <;> linarith [h1 (U i), h1 (S i), h2 (U i), h2 (S i)]
  have hbd i e : |f i e| ≤ 1 := by
    rw [abs_le]; dsimp [f]; constructor <;> linarith [(hb (train e) (S i)).1,
      (hb (train e) (S i)).2, (hb (train e) (U i)).1, (hb (train e) (U i)).2]
  refine (measureReal_mono ?_).trans (signed_bound f (by positivity) hq hp hsen hbd)
  intro e he
  have heq : (∑ i, cubeVal (e i) * f i e) = ∑ i, (L (A (T e (S, U)).1) ((T e (S, U)).2 i) -
      L (A (T e (S, U)).1) ((T e (S, U)).1 i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change cubeVal (e i) * (L (A (train e)) (U i) - L (A (train e)) (S i)) =
      L (A (train e)) ((mask e).piecewise U S i) - L (A (train e)) ((mask e).piecewise S U i)
    cases hi : e i <;> simp [Finset.piecewise, mask, hi]
  change _ < |∑ i, cubeVal (e i) * f i e|
  rwa [heq]

-- Given the training sample, the ghost sample evaluates one fixed predictor.
private lemma ghost_bound {n : ℕ} [NeZero n] {Z H : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] (L : H → Z → ℝ) (A : (Fin n → Z) → H) {p : ℝ} (hp : 0 ≤ p)
    (hm : Measurable fun w : (Fin n → Z) × Z => L (A w.1) w.2)
    (hb : ∀ x z, L (A x) z ∈ Set.Icc 0 1) :
    Tail ((sampleLaw ν).prod (sampleLaw ν))
      (fun w : (Fin n → Z) × (Fin n → Z) => risk L ν (A w.1) - empiricalRisk L w.2 (A w.1))
      (√(p / n)) (2 * exp (-p)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hr : Measurable fun S => risk L ν (A S) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  have he : Measurable fun w : (Fin n → Z) × (Fin n → Z) => empiricalRisk L w.2 (A w.1) :=
    (Finset.measurable_sum _ fun i _ => hm.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))).const_mul _
  apply prod_real_le_of_sections _ _ (measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((hr.comp measurable_fst).sub he))) (by positivity)
  intro S
  let F (_ : Unit) := L (A S)
  have hind : iIndepFun (fun i (x : Fin n → Z) => x i) (sampleLaw ν) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hh := measureReal_exists_abs_empiricalRisk_sub_risk_ge_le (ν := ν) (L := F) hind
    (fun i => measurable_pi_apply i)
    (fun i => (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq)
    (fun _ => hm.comp measurable_prodMk_left) (fun _ => Filter.Eventually.of_forall (hb S))
    (sqrt_nonneg (p / n))
  refine (measureReal_mono ?_).trans (hh.trans ?_)
  · intro U hU
    refine ⟨(), ?_⟩
    change √(p / n) < |risk L ν (A S) - empiricalRisk L U (A S)| at hU
    rw [abs_sub_comm] at hU
    exact hU.le
  · simp only [Fintype.card_unit, Nat.cast_one, mul_one, one_pow, div_one,
      sq_sqrt (div_nonneg hp hn.le)]
    gcongr
    field_simp; nlinarith

private lemma gap_tail {n : ℕ} [NeZero n] {Z H : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] (L : H → Z → ℝ) (A : (Fin n → Z) → H) {γ q p : ℝ}
    (hγ : 0 ≤ γ) (hq : 0 ≤ q) (hp : 0 ≤ p) (hstab : IsUniformlyStable L A γ)
    (hm : Measurable fun w : (Fin n → Z) × Z => L (A w.1) w.2)
    (hb : ∀ x z, L (A x) z ∈ Set.Icc 0 1) :
    Tail (sampleLaw ν) (fun S => risk L ν (A S) - empiricalRisk L S (A S))
      (2 * γ * (1 + 4 * Nat.clog 2 n * q) + 3 * √(p / n))
      (4 ^ (Nat.clog 2 n) * ((n + 1) * (2 * exp (-q))) + 4 * exp (-p)) := by
  let P := sampleLaw (n := n) ν
  let G (S : Fin n → Z) := risk L ν (A S) - empiricalRisk L S (A S)
  have hG : Measurable G := (hm.stronglyMeasurable.integral_prod_right'.measurable).sub
    ((Finset.measurable_sum _ fun i _ =>
      hm.comp (measurable_id.prodMk (measurable_pi_apply i))).const_mul _)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let d := 2 * γ * (1 + 4 * Nat.clog 2 n * q)
  let b := 4 ^ (Nat.clog 2 n) * ((n + 1) * (2 * exp (-q)))
  have hr : √((n : ℝ) * p) = n * √(p / n) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity), mul_pow, sq_sqrt (by positivity)]; field_simp
  have htwo := two_samples ν L A hγ hq hp hstab hm hb
  have hh : Tail (P.prod P) (fun w => empiricalRisk L w.2 (A w.1) - empiricalRisk L w.1 (A w.1))
      (d + 2 * √(p / n)) (b + 2 * exp (-p)) := by
    apply (measureReal_mono ?_).trans htwo
    intro w hw
    change d + 2 * √(p / n) < |(1 / (n : ℝ)) * (∑ i, L (A w.1) (w.2 i)) -
      (1 / n) * (∑ i, L (A w.1) (w.1 i))| at hw
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.mpr hn),
      one_div_mul_eq_div, lt_div_iff₀ hn] at hw
    change n * (2 * γ) * (1 + 4 * Nat.clog 2 n * q) + 2 * √(n * p) <
      |∑ i, (L (A w.1) (w.2 i) - L (A w.1) (w.1 i))|
    rw [hr]; dsimp [d] at hw; linarith
  have h := tail_add (ghost_bound ν L A hp hm hb) hh (h := fun w => G w.1)
    (by intro w; dsimp [G]; ring)
  let r := d + 3 * √(p / n)
  have he : MeasurableSet {S | r < |G S|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hG)
  have hfst : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  change P.real {S | r < |G S|} ≤ b + 4 * exp (-p)
  rw [← hfst.map_eq, map_measureReal_apply hfst.measurable he]
  have ha : √(p / n) + (d + 2 * √(p / n)) = r := by dsimp [r]; ring
  have hd : 2 * exp (-p) + (b + 2 * exp (-p)) = b + 4 * exp (-p) := by ring
  rwa [ha, hd] at h

private lemma depth_le {n : ℕ} (hn : 2 ≤ n) : (Nat.clog 2 n : ℝ) ≤ 4 * log n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 1 / 2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hln := log_le_log (show (0 : ℝ) < 2 by norm_num) hn'
  cases hk : Nat.clog 2 n with
  | zero => simp; linarith
  | succ j =>
    have hj := Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
    rw [hk] at hj
    have hj' : (2 : ℝ) ^ j ≤ n := by exact_mod_cast hj.le
    have h := log_le_log (by positivity) hj'
    rw [log_pow] at h
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg j)]

-- Allocate separate failure probabilities to the signed increments and the sampling errors.
private lemma confidence_scales {n : ℕ} (hn : 2 ≤ n) {δ γ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hγ : 0 ≤ γ) : ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧
      4 ^ (Nat.clog 2 n) * ((n + 1) * (2 * exp (-q))) + 4 * exp (-p) ≤ δ ∧
      2 * γ * (1 + 4 * Nat.clog 2 n * q) + 3 * √(p / n) ≤
        300 * (γ * log n * (1 + log (n / δ)) + √((1 + log (1 / δ)) / n)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hd := hδ.1
  have hd1 := hδ.2
  let k := Nat.clog 2 n
  let W := 8 * (4 : ℝ) ^ k * (n + 1)
  have hw : 0 < W := by dsimp [W]; positivity
  have h4 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have hw1 : 1 ≤ W := by
    dsimp [W]
    nlinarith [mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ (4 : ℝ) ^ k)]
  let p := log (8 / δ)
  let q := log (W / δ)
  have hp : 0 ≤ p := log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  have hq : 0 ≤ q := log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  refine ⟨p, q, hp, hq, ?_, ?_⟩
  · dsimp only [p, q]
    rw [exp_neg, exp_neg, exp_log (div_pos hw hd), exp_log (by positivity)]
    change (4 : ℝ) ^ k * (((n : ℝ) + 1) * (2 * (W / δ)⁻¹)) + 4 * (8 / δ)⁻¹ ≤ δ
    dsimp [W]; field_simp; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) k]
  have h2l : 1 / 2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h2u : log 2 ≤ 1 := by
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hl := log_le_log (by norm_num : (0 : ℝ) < 2) hn'
  have hdlog : log δ ≤ 0 := log_nonpos hd.le hd1.le
  have hk : (k : ℝ) ≤ 4 * log n := depth_le hn
  have hl8 : log 8 = 3 * log 2 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  have hl4 : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have hplus : log (n + 1 : ℝ) ≤ log 2 + log n := by
    rw [← log_mul (by norm_num) hnpos.ne']; apply log_le_log (by positivity); linarith
  let D := 1 + log (n / δ)
  let d := 1 + log (1 / δ)
  have hD : D = 1 + log n - log δ := by dsimp [D]; rw [log_div hnpos.ne' hd.ne']; ring
  have hd' : d = 1 - log δ := by simp [d, sub_eq_add_neg]
  have hp' : p ≤ 4 * d := by dsimp [p]; rw [log_div (by norm_num) hd.ne', hl8, hd']; linarith
  have hq' : q ≤ 9 * D := by
    dsimp [q, W]
    rw [log_div (by positivity) hd.ne', log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity), log_pow, hl8, hl4, hD]
    nlinarith [mul_le_mul_of_nonneg_left h2u (Nat.cast_nonneg k)]
  have hD1 : 1 ≤ D := by rw [hD]; linarith
  have hprod : (k : ℝ) * q ≤ (4 * log n) * (9 * D) := mul_le_mul hk hq' hq (by linarith)
  have hbase : 1 / 2 ≤ log n * D := by
    nlinarith [mul_le_mul_of_nonneg_left hD1 (show 0 ≤ log n by linarith)]
  have ha : 2 * γ * (1 + 4 * k * q) ≤ 300 * (γ * log n * D) := by
    nlinarith [mul_le_mul_of_nonneg_left hprod hγ, mul_le_mul_of_nonneg_left hbase hγ]
  have hs : √(p / n) ≤ 2 * √(d / n) := by
    calc _ ≤ √(4 * (d / n)) := by
            rw [← mul_div_assoc]
            exact sqrt_le_sqrt (div_le_div_of_nonneg_right hp' hnpos.le)
         _ = _ := by rw [sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
           rw [sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num]
  change 2 * γ * (1 + 4 * k * q) + 3 * √(p / n) ≤ 300 * (γ * log n * D + √(d / n))
  linarith [sqrt_nonneg (d / n)]

public section

-- The fixed signature names five hypotheses under `∀`. The proof uses them, but the
-- conclusion does not mention their names, which the syntactic binder linter flags.
set_option linter.unusedVariables false in
/-- **Feldman–Vondrák high-probability generalization bound.** There is a universal constant
`C > 0` such that, for every positive sample size `n`, confidence `δ ∈ (0, 1)` and stability
parameter `γ ≥ 0`, a `γ`-uniformly stable algorithm with loss in `[0, 1]` satisfies
`|R(A S) - R̂_S(A S)| ≤ C (γ log(n) log(e n / δ) + √(log(e / δ) / n))`
with probability at least `1 - δ` over an i.i.d. sample `S`.

The constant is independent of the example and predictor spaces, sample size, distribution,
loss, algorithm, stability parameter and confidence. The confidence logarithms are written as
`log(e / δ) = 1 + log(1 / δ)` and `log(e n / δ) = 1 + log(n / δ)`.
Joint measurability of `(S, z) ↦ L (A S) z` is made explicit so the risks and probability event
are measurable. The algorithm is represented by its deterministic loss profile; for an
internally randomized algorithm this can be its expected loss over internal randomness.

Source: V. Feldman and J. Vondrák, *High Probability Generalization Bounds for Uniformly
Stable Algorithms with Nearly Optimal Rate*, COLT 2019, arXiv:1902.10710v2, Theorem 1.1. Its
display writes the ordinary logarithms `log(n / δ)` and `log(1 / δ)`, whose sampling term
tends to zero as `δ` tends to one; the closing estimate of its proof in Section 3, after
Theorems 3.6 and 3.7, keeps `ln(5 n³ / δ)` and `ln(4 / δ)`, which gives the rate above for
every `δ ∈ (0, 1)` up to a universal constant. The confidence-logarithm convention follows
O. Bousquet, Y. Klochkov and N. Zhivotovskiy, *Sharper Bounds for Uniformly Stable
Algorithms*, COLT 2020, Section 2.1. -/
theorem feldmanVondrak_highProbability_generalization :
    ∃ C : ℝ, 0 < C ∧
      ∀ (𝒵 H : Type*) [MeasurableSpace 𝒵] (n : ℕ) [NeZero n]
        (ν : Measure 𝒵) [IsProbabilityMeasure ν] (L : H → 𝒵 → ℝ)
        (A : (Fin n → 𝒵) → H) (γ δ : ℝ)
        (hγ : 0 ≤ γ) (hδ : δ ∈ Set.Ioo 0 1)
        (hmeas : Measurable fun p : (Fin n → 𝒵) × 𝒵 => L (A p.1) p.2)
        (hbdd : ∀ S z, L (A S) z ∈ Set.Icc 0 1)
        (hstab : IsUniformlyStable L A γ),
        1 - δ ≤ (Measure.pi fun _ : Fin n => ν).real
          {S | |risk L ν (A S) - empiricalRisk L S (A S)| ≤
            C * (γ * Real.log (n : ℝ) * (1 + Real.log ((n : ℝ) / δ)) +
              Real.sqrt ((1 + Real.log (1 / δ)) / (n : ℝ)))} := by
  refine ⟨300, by norm_num, ?_⟩
  intro 𝒵 H _ n _ ν _ L A γ δ hγ hδ hmeas hbdd hstab
  by_cases hn : n = 1
  · subst n
    have hlog : 0 ≤ log (1 / δ) := log_nonneg ((le_div_iff₀ hδ.1).mpr (by linarith [hδ.2]))
    have hs : 1 ≤ √(1 + log (1 / δ)) := one_le_sqrt.mpr (by linarith)
    have hpoint (S : Fin 1 → 𝒵) : |risk L ν (A S) - empiricalRisk L S (A S)| ≤ 1 := by
      have h0 : 0 ≤ risk L ν (A S) := integral_nonneg fun z => (hbdd S z).1
      have h1 : |risk L ν (A S)| ≤ 1 := by
        simpa [risk, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := ν)
          (Filter.Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le
            ((abs_of_nonneg (hbdd S z).1).trans_le (hbdd S z).2))
      have he : empiricalRisk L S (A S) = L (A S) (S 0) := by simp [empiricalRisk]
      rw [he, abs_le]
      constructor <;> linarith [(hbdd S (S 0)).1, (hbdd S (S 0)).2, le_abs_self (risk L ν (A S))]
    have hu : {S : Fin 1 → 𝒵 | |risk L ν (A S) - empiricalRisk L S (A S)| ≤
        300 * √(1 + log (1 / δ))} = Set.univ := Set.eq_univ_of_forall fun S => by
      change _ ≤ _; linarith [hpoint S]
    simpa only [Nat.cast_one, log_one, mul_zero, zero_mul, zero_add, div_one, hu, probReal_univ]
      using (show 1 - δ ≤ 1 by linarith [hδ.1])
  obtain ⟨p, q, hp, hq, hd, hr⟩ :=
    confidence_scales (show 2 ≤ n by have := NeZero.ne n; omega) hδ hγ
  have ht := (gap_tail ν L A hγ hq hp hstab hmeas hbdd).trans hd
  let r := 2 * γ * (1 + 4 * Nat.clog 2 n * q) + 3 * √(p / n)
  let G (S : Fin n → 𝒵) := risk L ν (A S) - empiricalRisk L S (A S)
  have hu : {S | r < |G S|} ∪ {S | |G S| ≤ r} = Set.univ :=
    Set.eq_univ_of_forall fun S => lt_or_ge r |G S|
  have h := measureReal_union_le (μ := sampleLaw ν) {S | r < |G S|} {S | |G S| ≤ r}
  rw [hu, probReal_univ] at h
  change (sampleLaw ν).real {S | r < |G S|} ≤ δ at ht
  refine le_trans (b := (sampleLaw ν).real {S | |G S| ≤ r}) (by linarith) (measureReal_mono ?_)
  exact fun S hS => le_trans hS hr

end

end CSLibExt.MachineLearning.GeneralizationBounds
