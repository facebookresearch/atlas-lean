/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Sym
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FinCases

/-!
# Uniform draws for a ranked leaf split

One uniform coordinate selects among a positive number of leaves, and a second uniform
coordinate selects an unordered pair from a normalized nonnegative propagation row.
-/

@[expose] public section

namespace WantedExt.Biology.TypedCherryStrongLawWanted

open Set MeasureTheory Filter

private noncomputable def leafIndex (m : ℕ) (u : unitInterval) : ℕ :=
  min ⌊(u : ℝ) * m⌋₊ (m - 1)

private lemma leafIndex_lt {m : ℕ} (hm : 0 < m) (u : unitInterval) : leafIndex m u < m :=
  (min_le_right ..).trans_lt (by omega)

private lemma integrable_gate {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {p : A → Prop} [DecidablePred p] (hp : MeasurableSet {x | p x}) (a : ℝ) :
    Integrable (fun x => if p x then a else 0) μ := by
  apply Integrable.of_bound
    (Measurable.ite hp measurable_const measurable_const).aestronglyMeasurable ‖a‖
  exact ae_of_all _ fun x => by split_ifs <;> simp

private lemma uniform_threshold (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    (∫ v : unitInterval, if (v : ℝ) < p then (1 : ℝ) else 0) = p := by
  let x : unitInterval := ⟨p, hp⟩
  change (∫ v : unitInterval, (Iio x).indicator (fun _ => (1 : ℝ)) v) = p
  simp [Measure.real, ENNReal.toReal_ofReal hp.1, x]

private lemma uniform_index_cdf {m : ℕ} (hm : 0 < m) (k : ℕ) (hk : k ≤ m) :
    (∫ u : unitInterval, if leafIndex m u < k then (1 : ℝ) else 0) = k / (m : ℝ) := by
  rcases lt_or_eq_of_le hk with hk | rfl
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hi (u : unitInterval) : leafIndex m u < k ↔ (u : ℝ) < k / (m : ℝ) := by
      simp only [leafIndex, min_lt_iff, show ¬ m - 1 < k by omega, or_false,
        Nat.floor_lt (mul_nonneg u.2.1 hm'.le), lt_div_iff₀ hm']
    simp_rw [hi]
    exact uniform_threshold _ ⟨by positivity, (div_le_one hm').2 (by exact_mod_cast hk.le)⟩
  · simp [leafIndex_lt hm, hm.ne']

private lemma uniform_index_avg {m : ℕ} (hm : 0 < m) (f : ℕ → ℝ) :
    (∫ u : unitInterval, f (leafIndex m u)) = (∑ k ∈ Finset.range m, f k) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmeas : Measurable (leafIndex m) := by unfold leafIndex; fun_prop
  let I (k : ℕ) (u : unitInterval) : ℝ := if leafIndex m u < k then 1 else 0
  have hi (k : ℕ) : Integrable (I k) := by
    exact integrable_gate (measurableSet_lt hmeas measurable_const) 1
  have hsingle (k : ℕ) (hk : k < m) :
      (∫ u : unitInterval, if leafIndex m u = k then f k else 0) = f k / m := by
    have he (u : unitInterval) : (if leafIndex m u = k then f k else 0) =
        f k * (I (k + 1) u - I k u) := by
      unfold I
      split_ifs <;> first | omega | ring
    simp_rw [he]
    rw [integral_const_mul, integral_sub (hi _) (hi _), uniform_index_cdf hm _ hk,
      uniform_index_cdf hm _ hk.le, Nat.cast_succ]
    ring
  have he (u : unitInterval) : f (leafIndex m u) =
      ∑ k ∈ Finset.range m, if leafIndex m u = k then f k else 0 := by
    simp [Finset.mem_range.mpr (leafIndex_lt hm u)]
  conv_lhs => arg 2; ext u; rw [he u]
  rw [integral_finsetSum]
  · rw [Finset.sum_congr rfl (fun k hk => hsingle k (Finset.mem_range.mp hk)),
      ← Finset.sum_div]
  · intro k _
    exact integrable_gate (measurableSet_eq_fun hmeas measurable_const) _

private lemma sum_pairs (f : Sym2 (Fin 2) → ℝ) :
    ∑ s, f s = f s(0, 0) + f s(0, 1) + f s(1, 1) := by
  have h : (Finset.univ : Finset (Sym2 (Fin 2))) = {s(0, 0), s(0, 1), s(1, 1)} := by decide
  rw [h]
  simp [Finset.sum_insert, add_assoc, show s((0 : Fin 2), 0) ≠ s(0, 1) by decide,
    show s((0 : Fin 2), 0) ≠ s(1, 1) by decide, show s((0 : Fin 2), 1) ≠ s(1, 1) by decide]


private abbrev Propagation := Fin 2 → Sym2 (Fin 2) → ℝ

private lemma prob_bounds {q : Propagation} (hq : ∀ i s, 0 ≤ q i s)
    (hsum : ∀ i, ∑ s, q i s = 1) (i : Fin 2) :
    q i s(0, 0) ∈ Icc (0 : ℝ) 1 ∧ q i s(0, 0) + q i s(0, 1) ∈ Icc (0 : ℝ) 1 := by
  have h := hsum i
  rw [sum_pairs] at h
  have h0 := hq i s(0, 0)
  have h1 := hq i s(0, 1)
  have h2 := hq i s(1, 1)
  exact ⟨⟨h0, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Child types selected by the second noise coordinate at a leaf of type `i`. -/
noncomputable def splitChildren (q : Fin 2 → Sym2 (Fin 2) → ℝ) (v : unitInterval) (i : Fin 2) :
    Fin 2 × Fin 2 :=
  if (v : ℝ) < q i s(0, 0) then (0, 0)
  else if (v : ℝ) < q i s(0, 0) + q i s(0, 1) then (0, 1) else (1, 1)

private def cherryAt (i : Fin 2) (s : Sym2 (Fin 2)) : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun u a b => if u = i ∧ s(a, b) = s then 1 else 0

private lemma mean_kids_cherry {q : Propagation} (hq : ∀ i s, 0 ≤ q i s)
    (hsum : ∀ i, ∑ s, q i s = 1) (i j : Fin 2) (s : Sym2 (Fin 2)) :
    (∫ v : unitInterval, cherryAt i s j (splitChildren q v j).1 (splitChildren q v j).2) =
      if j = i then q i s else 0 := by
  by_cases h : j = i
  · subst j
    let a := q i s(0, 0)
    let b := q i s(0, 1)
    let x : ℝ := if s(0, 0) = s then 1 else 0
    let y : ℝ := if s(0, 1) = s then 1 else 0
    let z : ℝ := if s(1, 1) = s then 1 else 0
    let I (p : ℝ) (v : unitInterval) : ℝ := if (v : ℝ) < p then 1 else 0
    have hi p : Integrable (I p) := integrable_gate
      (measurableSet_lt measurable_subtype_coe (measurable_const (a := p))) 1
    have he (v : unitInterval) : cherryAt i s i (splitChildren q v i).1 (splitChildren q v i).2 =
        (x - y) * I a v + (y - z) * I (a + b) v + z := by
      by_cases h1 : (v : ℝ) < q i s(0, 0)
      · have h2 : (v : ℝ) < q i s(0, 0) + q i s(0, 1) := by linarith [hq i s(0, 1)]
        simp [I, a, b, cherryAt, splitChildren, h1, h2, x]
      · by_cases h2 : (v : ℝ) < q i s(0, 0) + q i s(0, 1)
        · simp [I, a, b, cherryAt, splitChildren, h1, h2, y]
        · simp [I, a, b, cherryAt, splitChildren, h1, h2, z]
    simp_rw [he]
    rw [integral_add (f := fun v => (x - y) * I a v + (y - z) * I (a + b) v)
      (((hi a).const_mul _).add ((hi (a + b)).const_mul _)) (integrable_const _),
      integral_add ((hi a).const_mul _) ((hi (a + b)).const_mul _), integral_const_mul,
      integral_const_mul, uniform_threshold _ (prob_bounds hq hsum i).1,
      uniform_threshold _ (prob_bounds hq hsum i).2]
    have hs := hsum i
    rw [sum_pairs] at hs
    have hcases : s = s(0, 0) ∨ s = s(0, 1) ∨ s = s(1, 1) := by
      clear x y z he
      induction s using Sym2.ind with
      | h p r => fin_cases p <;> fin_cases r <;> decide
    rcases hcases with rfl | rfl | rfl <;> simp [x, y, z]
    linarith
  · simp [cherryAt, h]

/-- The first uniform noise coordinate selects an index uniformly among `m > 0` leaves.
For nonnegative, normalized propagation rows, the second coordinate realizes that row of `q`. -/
public theorem typed_split_draw_laws (q : Fin 2 → Sym2 (Fin 2) → ℝ) (m : ℕ) (hm : 0 < m) :
    (∀ f : ℕ → ℝ, (∫ u : unitInterval, f (min ⌊(u : ℝ) * m⌋₊ (m - 1))) =
      (∑ k ∈ Finset.range m, f k) / m) ∧
    ((∀ i s, 0 ≤ q i s) → (∀ i, ∑ s, q i s = 1) → ∀ i s,
      (∫ v : unitInterval, if s((splitChildren q v i).1, (splitChildren q v i).2) = s
        then (1 : ℝ) else 0) = q i s) := by
  refine ⟨uniform_index_avg hm, fun hq hs i s => ?_⟩
  simpa only [cherryAt, true_and, eq_self, ite_true] using mean_kids_cherry hq hs i i s

end WantedExt.Biology.TypedCherryStrongLawWanted
