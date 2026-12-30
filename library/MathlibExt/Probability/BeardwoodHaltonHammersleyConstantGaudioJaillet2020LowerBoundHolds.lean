/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BeardwoodHaltonHammersleyConstantDefs

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Independence.InfinitePi

/-!
# Gaudio–Jaillet lower bound for the BHH constant

This module proves `gaudioJaillet2020LowerBound_holds`: the Beardwood–Halton–Hammersley constant
$\beta_2$ of the unit square satisfies $0.6277 \le \beta_2$.

## Proof outline

The argument is a self-contained nearest-neighbour bound.

* For a radius $r$, a point earns credit $1/2$ for each of its two tour neighbours that it lacks
  among the points within distance $r$, and credit $1/3$ when it lies in an isolated triangle
  (three points whose only neighbours within distance $r$ are each other). Every closed tour
  through $n \ge 4$ points has at least as many edges of length at least $r$ as the total credit.
* Integrating over $r = t / \sqrt n$ with $t \in (0, R]$ bounds the normalized shortest tour
  length below by the integral of the mean credit.
* The expected credit of a point at distance at least $r$ from the boundary is bounded below
  by conditioning on the points that fall in its disk of radius $r$. The disk may be empty,
  hold one point, or hold two points that form an isolated triangle. Two estimates control
  the triangle case: the lens of two disks of radius $r$ whose centres are within distance $r$
  has area at least $\frac{7}{20} \pi r^2$, and the union of three such disks has area at most
  $\frac{23}{10} \pi r^2$.
* As $n \to \infty$ the bound tends to
  $e^{-\pi t^2} + \frac{\pi}{2} t^2 e^{-\pi t^2}
  + \frac{7}{120} \pi^2 t^4 e^{-\frac{23}{10} \pi t^2}$, whose integral over $(0, \infty)$
  is $\frac{1}{2} + \frac{1}{8} + \frac{21}{960 \cdot (23/10)^{5/2}} > 0.6277$.
* The almost sure convergence of `unitSquareBHHTheorem_holds` and dominated convergence carry
  this bound over to $\beta_2$.

## References

* J. Gaudio and P. Jaillet, *An improved lower bound for the Traveling Salesman constant*,
  Oper. Res. Lett. 48 (2020), 67–70 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.BeardwoodHaltonHammersleyConstantWanted

open MeasureTheory Filter

section Helpers

variable {ι : Type} [Fintype ι]

private def triangle (v : ι → PlanarPoint) (r : ℝ) (i : ι) : Prop :=
  ∃ s : Finset ι, s.card = 3 ∧ i ∈ s ∧ ∀ a ∈ s, ∀ b, b ≠ a →
    (dist (v a) (v b) < r ↔ b ∈ s)

open Classical in
private noncomputable def deficit (v : ι → PlanarPoint) (r : ℝ) (i : ι) : ℝ :=
  ↑(2 - (Finset.univ.filter fun j => j ≠ i ∧ dist (v i) (v j) < r).card)

open Classical in
private noncomputable def bonus (v : ι → PlanarPoint) (r : ℝ) (i : ι) : ℝ :=
  if triangle v r i then 1 else 0

private noncomputable def miss (v : ι → PlanarPoint) (r : ℝ) (i j : ι) : ℝ :=
  if dist (v i) (v j) < r then 0 else 1

private lemma deficit_le (v : ι → PlanarPoint) (r : ℝ) {i j k : ι}
    (h : j ≠ i) (g : k ≠ i) (d : j ≠ k) :
    deficit v r i ≤ miss v r i j + miss v r i k := by
  classical
  let s := Finset.univ.filter fun b => b ≠ i ∧ dist (v i) (v b) < r
  have hj (a : dist (v i) (v j) < r) : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, a⟩
  have hk (a : dist (v i) (v k) < r) : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, a⟩
  change ((2 - s.card : ℕ) : ℝ) ≤ _
  unfold miss
  split_ifs with a b b
  · have hs : ({j, k} : Finset ι) ⊆ s := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hj a
      · exact hk b
    have hc := Finset.card_le_card hs
    simp [d] at hc
    simp [Nat.sub_eq_zero_of_le hc]
  · have := Finset.card_pos.mpr (show s.Nonempty from ⟨j, hj a⟩)
    rw [zero_add]
    exact_mod_cast (show 2 - s.card ≤ 1 by omega)
  · have := Finset.card_pos.mpr (show s.Nonempty from ⟨k, hk b⟩)
    rw [add_zero]
    exact_mod_cast (show 2 - s.card ≤ 1 by omega)
  · exact_mod_cast (show 2 - s.card ≤ 1 + 1 by omega)

private lemma triangle_zero {v : ι → PlanarPoint} {r : ℝ} {i : ι} (h : triangle v r i) :
    deficit v r i = 0 := by
  classical
  obtain ⟨s, hs, hi, he⟩ := h
  have sub : s.erase i ⊆ Finset.univ.filter (fun j => j ≠ i ∧ dist (v i) (v j) < r) := by
    intro j hj
    obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, (he i hi j hne).mpr hj⟩
  have hc := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hi, hs] at hc
  simp [deficit, Nat.sub_eq_zero_of_le (show 2 ≤ _ from hc)]

private def separated (p : Equiv.Perm ι) : Prop :=
  ∀ i, p i ≠ i ∧ p (p i) ≠ i ∧ p (p (p i)) ≠ i

private lemma exits (v : ι → PlanarPoint) (r : ℝ) (p : Equiv.Perm ι) (hp : separated p) :
    ∑ i, bonus v r i ≤ 3 * ∑ i, bonus v r i * miss v r i (p i) := by
  classical
  let e (i : ι) := bonus v r i * miss v r i (p i)
  have hn (i) : 0 ≤ e i := by unfold e bonus miss; split_ifs <;> norm_num
  have localBound (i) : bonus v r i ≤ e i + e (p i) + e (p (p i)) := by
    by_cases ht : triangle v r i
    · rw [bonus, ite_eq_left ht]
      obtain ⟨s, hs, hi, he⟩ := ht
      have step (j) (hj : j ∈ s) : p j ∈ s ∨ e j = 1 := by
        by_cases a : dist (v j) (v (p j)) < r
        · exact Or.inl ((he j hj _ (hp j).1).mp a)
        · have ht : triangle v r j := ⟨s, hs, hj, he⟩
          simp [e, bonus, miss, ht, a]
      rcases step i hi with h₁ | h₁
      · rcases step _ h₁ with h₂ | h₂
        · rcases step _ h₂ with h₃ | h₃
          · have sub : ({p (p (p i)), p (p i), p i, i} : Finset ι) ⊆ s := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl <;> assumption
            have hc := Finset.card_le_card sub
            simp [hs, (hp i).1, (hp i).2.1, (hp i).2.2, (hp (p i)).1,
              (hp (p i)).2.1, (hp (p (p i))).1] at hc
          · linarith [hn i, hn (p i)]
        · linarith [hn i, hn (p (p i))]
      · linarith [hn (p i), hn (p (p i))]
    · rw [bonus, ite_eq_right ht]
      exact add_nonneg (add_nonneg (hn _) (hn _)) (hn _)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => localBound i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp p e,
    Equiv.sum_comp p (fun i => e (p i)), Equiv.sum_comp p e] at h
  change _ ≤ 3 * ∑ i, e i
  linarith

private noncomputable def credit (v : ι → PlanarPoint) (r : ℝ) (i : ι) : ℝ :=
  deficit v r i / 2 + bonus v r i / 3

omit [Fintype ι] in
private lemma reverse_sep {p : Equiv.Perm ι} (hp : separated p) : separated p.symm := by
  intro i
  refine ⟨?_, ?_, ?_⟩
  · simpa using ((hp (p.symm i)).1).symm
  · simpa using ((hp (p.symm (p.symm i))).2.1).symm
  · simpa using ((hp (p.symm (p.symm (p.symm i)))).2.2).symm

private lemma credit_le (v : ι → PlanarPoint) (r : ℝ) (p : Equiv.Perm ι) (hp : separated p) :
    ∑ i, credit v r i ≤ ∑ i, miss v r i (p i) := by
  have h (i) : deficit v r i + bonus v r i * miss v r i (p i) +
      bonus v r i * miss v r i (p.symm i) ≤ miss v r i (p i) + miss v r i (p.symm i) := by
    by_cases hi : triangle v r i
    · simp [triangle_zero hi, bonus, hi]
    · have hd : p i ≠ p.symm i := fun he => (hp i).2.1 (by rw [he, p.apply_symm_apply])
      simpa [bonus, hi] using deficit_le v r (hp i).1 (reverse_sep hp i).1 hd
  have ha := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  simp only [Finset.sum_add_distrib] at ha
  have hb : ∑ i, miss v r i (p.symm i) = ∑ i, miss v r i (p i) := by
    rw [← Equiv.sum_comp p (fun i => miss v r i (p.symm i))]
    simp only [Equiv.symm_apply_apply, miss, dist_comm (v (p _))]
  unfold credit
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
  linarith [exits v r p hp, exits v r p.symm (reverse_sep hp)]

private lemma tour_credit {n : ℕ} (v : Fin (n + 4) → PlanarPoint) (r : ℝ)
    (σ : Equiv.Perm (Fin (n + 4))) :
    ∑ i, credit v r i ≤ ∑ i, miss v r (σ i) (σ (cyclicNext i)) := by
  let q := Equiv.addRight (1 : Fin (n + 4))
  let p := (σ.symm.trans q).trans σ
  have hq (i) : q i = cyclicNext i := by ext; simp [q, cyclicNext, Fin.val_add]
  have hp : separated p := by
    intro i
    obtain ⟨j, rfl⟩ := σ.surjective i
    have h2 : (1 : Fin (n + 4)) + 1 ≠ 0 := by
      intro he
      have := congrArg Fin.val he
      simp [Fin.val_add, Nat.mod_eq_of_lt (show 2 < n + 4 by omega)] at this
    have h3 : (1 : Fin (n + 4)) + (1 + 1) ≠ 0 := by
      intro he
      have := congrArg Fin.val he
      simp [Fin.val_add, Nat.mod_eq_of_lt (show 2 < n + 4 by omega),
        Nat.mod_eq_of_lt (show 3 < n + 4 by omega)] at this
    simp [p, q, add_assoc, h2, h3]
  refine (credit_le v r p hp).trans_eq ?_
  rw [← Equiv.sum_comp σ (fun i => miss v r i (p i))]
  simp [p, hq]

local instance : MeasurableSpace PlanarPoint := borel PlanarPoint
local instance : BorelSpace PlanarPoint := ⟨rfl⟩

private lemma measurable_credit {Ω : Type} [MeasurableSpace Ω] (v : Ω → ι → PlanarPoint)
    (r : Ω → ℝ) (hv : ∀ i, Measurable fun x => v x i) (hr : Measurable r) (i : ι) :
    Measurable fun x => credit (v x) (r x) i := by
  classical
  let graph (x : Ω) (a b : ι) : Bool := if dist (v x a) (v x b) < r x then true else false
  have hg : Measurable graph := Measurable.of_eval fun a => Measurable.of_eval fun b =>
    measurable_const.ite (measurableSet_lt ((hv a).dist (hv b)) hr) measurable_const
  have hf : Function.FactorsThrough (fun x => credit (v x) (r x) i) graph := by
    intro x y h
    have he (a b) : dist (v x a) (v x b) < r x ↔ dist (v y a) (v y b) < r y := by
      simpa [graph] using congrArg (fun g : ι → ι → Bool => g a b = true) h
    simp only [credit, deficit, bonus, triangle, he]
    congr 5
  obtain ⟨f, eq⟩ := (Function.factorsThrough_iff _).mp hf
  rw [eq]
  exact (measurable_of_finite f).comp hg

private lemma credit_bounds (v : ι → PlanarPoint) (r : ℝ) (i : ι) :
    credit v r i ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hi : triangle v r i
  · norm_num [credit, triangle_zero hi, bonus, hi]
  · have hd : deficit v r i ≤ 2 := by
      unfold deficit
      exact_mod_cast Nat.sub_le 2 _
    have hn : 0 ≤ deficit v r i := by unfold deficit; positivity
    simp only [Set.mem_Icc, credit, bonus, ite_eq_right hi]
    constructor <;> linarith

private noncomputable abbrev window (R : ℝ) := volume.restrict (Set.Ioc (0 : ℝ) R)

private noncomputable def profile {n : ℕ} (v : Fin n → PlanarPoint) (t : ℝ) :=
  (∑ i, credit v (t / Real.sqrt n) i) / n

private lemma profile_bounds {n : ℕ} (v : Fin n → PlanarPoint) (t : ℝ) :
    profile v t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (credit_bounds _ _ _).1)
    (Nat.cast_nonneg _), ?_⟩
  apply div_le_of_le_mul₀ (by positivity) zero_le_one
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (credit_bounds v (t / Real.sqrt n) i).2

private lemma measurable_profile {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (v : Ω → Fin n → PlanarPoint) (t : Ω → ℝ) (hv : ∀ i, Measurable fun x => v x i)
    (ht : Measurable t) : Measurable fun x => profile (v x) (t x) :=
  (Finset.measurable_fun_sum _ fun i _ =>
    measurable_credit v _ hv (ht.div_const _) i).div_const _

private lemma profile_integrable {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (v : Ω → Fin n → PlanarPoint) (t : Ω → ℝ)
    (hv : ∀ i, Measurable fun x => v x i) (ht : Measurable t) :
    Integrable (fun x => profile (v x) (t x)) μ := by
  refine Integrable.of_bound (measurable_profile v t hv ht).aestronglyMeasurable 1
    (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (profile_bounds _ _).1]
  exact (profile_bounds _ _).2

private lemma edge_integral (R d s : ℝ) (hd : 0 ≤ d) (hs : 0 < s) :
    (∫ t, if d < t / s then (0 : ℝ) else 1 ∂window R) ≤ d * s := by
  have he : (fun t => if d < t / s then (0 : ℝ) else 1) =
      (Set.Iic (d * s)).indicator (fun _ => (1 : ℝ)) := by
    ext t
    simp [Set.indicator, lt_div_iff₀ hs, ← not_le, ite_not]
  rw [he, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one,
    measureReal_restrict_apply measurableSet_Iic]
  have h : Set.Iic (d * s) ∩ Set.Ioc 0 R ⊆ Set.Ioc 0 (d * s) := fun _ ht => ⟨ht.2.1, ht.1⟩
  simpa [Real.volume_real_Ioc, max_eq_left (mul_nonneg hd hs.le)] using
    measureReal_mono (μ := volume) h (by simp)

private lemma profile_le_length {n : ℕ} (hn : 4 ≤ n) (v : Fin n → PlanarPoint) (R : ℝ) :
    (∫ t, profile v t ∂window R) ≤ shortestTourLength v / Real.sqrt n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let n := m + 4
  have hs : 0 < Real.sqrt n := by unfold n; positivity
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    (f := tourLength v) ⟨Equiv.refl _, Finset.mem_univ _⟩
  let d (i : Fin n) := dist (v (σ i)) (v (σ (cyclicNext i)))
  let e (i : Fin n) (t : ℝ) : ℝ := if d i < t / Real.sqrt n then 0 else 1
  have hi (i) : Integrable (e i) (window R) := by
    have hm : Measurable (e i) := measurable_const.ite
      (measurableSet_lt measurable_const (measurable_id.div_const _)) measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun t => ?_)
    unfold e; split <;> norm_num
  calc
    _ ≤ ∫ t, (∑ i, e i t) / n ∂window R := by
      apply integral_mono (profile_integrable _ (fun _ => v) id (fun _ => measurable_const)
        measurable_id) ((integrable_finsetSum _ fun i _ => hi i).div_const _)
      exact fun t => div_le_div_of_nonneg_right (tour_credit v _ σ) (Nat.cast_nonneg _)
    _ = (∑ i, ∫ t, e i t ∂window R) / n := by
      rw [integral_div, integral_finsetSum _ fun i _ => hi i]
    _ ≤ (∑ i, d i * Real.sqrt n) / n := div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => edge_integral R (d i) _ dist_nonneg hs) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul, shortestTourLength, hσ]
      change tourLength v σ * Real.sqrt n / n = tourLength v σ / Real.sqrt n
      rw [div_eq_div_iff (by unfold n; positivity) hs.ne', mul_assoc, Real.mul_self_sqrt
        (Nat.cast_nonneg _)]

private instance : IsProbabilityMeasure unitSquareUniformLaw :=
  unitSquareBHHTheorem_holds.1.1.some.isIID.2.1

private noncomputable abbrev law (n : ℕ) :=
  Measure.pi fun _ : Fin n => unitSquareUniformLaw

private noncomputable abbrev sequenceLaw :=
  Measure.infinitePi fun _ : ℕ => unitSquareUniformLaw

private lemma limit_sample : ∀ᵐ x ∂sequenceLaw,
    Tendsto (fun n : ℕ => shortestTourLength (fun i : Fin n => x i) / Real.sqrt n)
      atTop (nhds β₂) := by
  let a : IIDRealization unitSquareUniformLaw :=
    ⟨ℕ → PlanarPoint, inferInstance, sequenceLaw, fun i x => x i, inferInstance, inferInstance,
      fun i => measurable_pi_apply i,
      ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id,
      fun i => Measure.infinitePi_map_eval (fun _ => unitSquareUniformLaw) i⟩
  have h : ∀ᵐ x ∂sequenceLaw,
      Tendsto (normalizedTourLength (fun i x => x i) x) atTop (nhds β₂) :=
    unitSquareBHHTheorem_holds.1.2 a
  filter_upwards [h] with x hx
  apply hx.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [normalizedTourLength, hn]

private noncomputable def meanProfile (n : ℕ) (t : ℝ) :=
  ∫ v, profile v t ∂law n

private lemma profile_reduction (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ᶠ n in atTop, (6277 : ℝ) / 10000 ≤ ∫ t, meanProfile n t ∂window R) :
    gaudioJaillet2020LowerBound := by
  let F (n : ℕ) (x : ℕ → PlanarPoint) (t : ℝ) := profile (fun i : Fin n => x i) t
  let G (n : ℕ) (x : ℕ → PlanarPoint) := ∫ t, F n x t ∂window R
  have hI (n) : Integrable (Function.uncurry (F n)) (sequenceLaw.prod (window R)) :=
    profile_integrable (n := n) (sequenceLaw.prod (window R)) (fun p i => p.1 i) Prod.snd
      (fun i => (measurable_pi_apply _).comp measurable_fst) measurable_snd
  have hG (n) : Integrable (G n) sequenceLaw := (hI n).integral_prod_left
  have he (n) : (∫ t, meanProfile n t ∂window R) = ∫ x, G n x ∂sequenceLaw := by
    have hp : MeasurePreserving (fun x : ℕ → PlanarPoint => fun i : Fin n => x i)
        sequenceLaw (law n) := by
      refine ⟨Measurable.of_eval fun _ => measurable_pi_apply _, ?_⟩
      unfold sequenceLaw law
      rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
    unfold G
    rw [integral_integral_swap (hI n)]
    apply integral_congr_ae
    exact .of_forall fun t => (hp.hasLaw.integral_comp
      (measurable_profile (n := n) (fun v => v) (fun _ => t) (fun i => measurable_pi_apply i)
        measurable_const).aestronglyMeasurable).symm
  have hub (n x) : G n x ≤ R := by
    have hi : Integrable (F n x) (window R) :=
      profile_integrable (window R) (fun _ i => x (i : Fin n)) id (fun _ => measurable_const)
        measurable_id
    have ht := integral_mono hi (integrable_const (1 : ℝ))
      (fun t => (profile_bounds (fun i : Fin n => x i) t).2)
    simpa [G, window, Real.volume_real_Ioc, max_eq_left hR] using ht
  have hb : 0 ≤ β₂ := le_trans (by norm_num : (0 : ℝ) ≤ 5 / 8) bhh1959LowerBound_holds
  let H (n : ℕ) (x : ℕ → PlanarPoint) := max (G n x) β₂
  have ht : Tendsto (fun n => ∫ x, H n x ∂sequenceLaw) atTop (nhds β₂) := by
    have hm (n) : Integrable (H n) sequenceLaw := (hG n).sup (integrable_const _)
    have hl : ∀ᵐ x ∂sequenceLaw, Tendsto (fun n => H n x) atTop (nhds β₂) := by
      filter_upwards [limit_sample] with x hx
      have hx' := hx.max (tendsto_const_nhds (x := β₂))
      rw [max_self] at hx'
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx'
        (.of_forall fun n => le_max_right _ _) ?_
      filter_upwards [eventually_ge_atTop 4] with n hn
      exact max_le_max (profile_le_length hn (fun i => x i) R) le_rfl
    simpa using tendsto_integral_of_dominated_convergence (μ := sequenceLaw)
      (F := H) (f := fun _ => β₂) (fun _ => max R β₂)
      (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun x => by
        unfold H
        rw [Real.norm_eq_abs, abs_of_nonneg (hb.trans (le_max_right (G n x) _))]
        exact max_le_max (hub n x) le_rfl) hl
  apply ge_of_tendsto ht
  filter_upwards [h] with n hn
  rw [he] at hn
  exact hn.trans (integral_mono (hG n) ((hG n).sup (integrable_const _))
    (fun x => le_max_left _ _))

open Metric Set

private noncomputable def squeeze : PlanarPoint →ₗ[ℝ] PlanarPoint where
  toFun x := !₂[x 0 / 2, 7 * x 1 / 10]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp <;> ring

private lemma det_squeeze : LinearMap.det squeeze = (7 : ℝ) / 20 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  norm_num [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, squeeze]

private lemma disk_volume (x : PlanarPoint) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp)]
  simp [ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

private lemma squeezed_norm {r d : ℝ} (hd : d ^ 2 ≤ r ^ 2) (hr : 0 < r)
    {v : PlanarPoint} (hv : ‖v‖ < r) :
    ‖squeeze v + !₂[d / 2, (0 : ℝ)]‖ < r := by
  have h := (sq_lt_sq₀ (norm_nonneg _) hr.le).mpr hv
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
  apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [squeeze]
  nlinarith [sq_nonneg (v 0 - d), sq_nonneg (v 1)]

private lemma lens (x y : PlanarPoint) {r : ℝ} (hxy : dist x y < r) :
    7 / 20 * (Real.pi * r ^ 2) ≤ volume.real (ball x r ∩ ball y r) := by
  let d := dist x y
  have hd : 0 ≤ d := dist_nonneg
  have hr : 0 < r := hd.trans_lt hxy
  let u : PlanarPoint := !₂[d, 0]
  have hu : ‖u‖ = ‖y - x‖ := by
    rw [← dist_eq_norm, dist_comm]
    apply (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).mp
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, u, d]
  let e := (Submodule.span ℝ ({u - (y - x)} : Set PlanarPoint))ᗮ.reflection
  have he : e u = y - x := Submodule.reflection_sub hu
  let f (z : PlanarPoint) := x + e z
  have hf : MeasurePreserving f volume volume :=
    (measurePreserving_add_left volume x).comp e.measurePreserving
  let a : PlanarPoint := !₂[d / 2, 0]
  have ha : a - u = !₂[-d / 2, (0 : ℝ)] := by
    ext i; fin_cases i <;> simp [a, u]; ring
  have hsub : squeeze '' ball 0 r ⊆ (fun z => f (z + a)) ⁻¹' (ball x r ∩ ball y r) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_ball, dist_zero_right] at hv
    have hd2 : d ^ 2 ≤ r ^ 2 := (sq_le_sq₀ hd hr.le).mpr hxy.le
    change dist (x + e (squeeze v + a)) x < r ∧ dist (x + e (squeeze v + a)) y < r
    constructor
    · rw [dist_eq_norm, add_sub_cancel_left, e.norm_map]
      exact squeezed_norm hd2 hr hv
    · have hy : y = x + e u := by rw [he]; abel
      rw [hy, dist_add_left, dist_eq_norm, ← map_sub, e.norm_map, add_sub_assoc, ha]
      exact squeezed_norm (by rwa [neg_sq]) hr hv
  have hp := hf.comp (measurePreserving_add_right volume a)
  have hmeas : MeasurableSet (ball x r ∩ ball y r) := measurableSet_ball.inter measurableSet_ball
  have hm := measure_mono (μ := volume) hsub
  change volume (squeeze '' ball 0 r) ≤ volume (((f ∘ (· + a))) ⁻¹' (ball x r ∩ ball y r)) at hm
  rw [hp.measure_preimage hmeas.nullMeasurableSet, Measure.addHaar_image_linearMap,
    det_squeeze, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 20)] at hm
  have h := ENNReal.toReal_mono (measure_ne_top_of_subset inter_subset_left
    measure_ball_ne_top) hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 7 / 20)] at h
  rw [← disk_volume (0 : PlanarPoint) hr.le]
  exact h

private noncomputable abbrev μ := unitSquareUniformLaw

private abbrev Sample (n : ℕ) := Fin n → PlanarPoint

private def bounded {n : ℕ} (f : Sample n → ℝ) :=
  Measurable f ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1

private lemma bounded.intg {n : ℕ} {f : Sample n → ℝ} (hf : bounded f) :
    Integrable f (law n) :=
  Integrable.of_bound hf.1.aestronglyMeasurable 1 (.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf.2 x).1]
    exact (hf.2 x).2)

private noncomputable def insertPoint {n : ℕ} (i : Fin (n + 1)) (x : PlanarPoint)
    (v : Sample n) : Sample (n + 1) := i.insertNth x v

private lemma bounded.insert {n : ℕ} {f : Sample (n + 1) → ℝ} (hf : bounded f)
    (i : Fin (n + 1)) (x : PlanarPoint) : bounded (fun v => f (insertPoint i x v)) :=
  ⟨hf.1.comp ((MeasurableEquiv.piFinSuccAbove (fun _ => PlanarPoint) i).symm.measurable.comp
    (measurable_const.prodMk measurable_id)), fun _ => hf.2 _⟩

private lemma local_expectation {n : ℕ} {f : Sample (n + 1) → ℝ} (hf : bounded f)
    (i : Fin (n + 1)) {B : Set PlanarPoint} (hB : MeasurableSet B) (a : ℝ)
    (ha : ∀ x ∈ B, a ≤ ∫ v, f (insertPoint i x v) ∂law n) :
    μ.real B * a ≤ ∫ v, f v ∂law (n + 1) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => PlanarPoint) i
  have hp : MeasurePreserving e (law (n + 1)) (μ.prod (law n)) :=
    measurePreserving_piFinSuccAbove _ i
  have hi := hp.symm.integrable_comp_of_integrable hf.intg
  rw [← hp.symm.integral_comp' f, integral_prod (fun p => f (e.symm p)) hi]
  rw [← smul_eq_mul, ← integral_indicator_const a hB]
  apply integral_mono ((integrable_const _).indicator hB) hi.integral_prod_left
  intro x
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    exact ha x hx
  · rw [indicator_of_notMem hx]
    exact integral_nonneg fun v => (hf.2 _).1

private lemma void_expectation {n : ℕ} {f : Sample n → ℝ} (hf : bounded f)
    {B : Set PlanarPoint} (hB : MeasurableSet B) (a : ℝ)
    (ha : ∀ v, (∀ j, v j ∉ B) → a ≤ f v) :
    (1 - μ.real B) ^ n * a ≤ ∫ v, f v ∂law n := by
  let s : Set (Sample n) := univ.pi fun _ => Bᶜ
  have hs : MeasurableSet s := MeasurableSet.pi countable_univ fun _ _ => hB.compl
  have he : (law n).real s = (1 - μ.real B) ^ n := by
    rw [← probReal_compl_eq_one_sub hB]
    simp [s, law, measureReal_def, Measure.pi_pi, μ]
  rw [← he, ← smul_eq_mul, ← integral_indicator_const a hs]
  apply integral_mono ((integrable_const _).indicator hs) hf.intg
  intro v
  by_cases h : v ∈ s
  · rw [indicator_of_mem h]
    exact ha v (fun i => h i (mem_univ _))
  · rw [indicator_of_notMem h]
    exact (hf.2 v).1

private noncomputable def countIn {n : ℕ} (B : Set PlanarPoint) (v : Sample n) : ℝ :=
  ∑ j, B.indicator (fun _ => (1 : ℝ)) (v j)

private noncomputable def share {n : ℕ} (B : Set PlanarPoint) (f : Sample n → ℝ)
    (v : Sample n) := f v / max 1 (countIn B v)

private lemma bounded.shareBound {n : ℕ} {f : Sample n → ℝ} (hf : bounded f)
    {B : Set PlanarPoint} (hB : MeasurableSet B) : bounded (share B f) := by
  have hm : Measurable (countIn (n := n) B) :=
    Finset.measurable_fun_sum _ fun i _ =>
      (measurable_const.indicator hB).comp (measurable_pi_apply i)
  refine ⟨hf.1.div (measurable_const.max hm), fun v =>
    ⟨div_nonneg (hf.2 v).1 (le_max_of_le_left zero_le_one), ?_⟩⟩
  exact div_le_one_of_le₀ ((hf.2 v).2.trans (le_max_left _ _)) (le_max_of_le_left zero_le_one)

private lemma expand_expectation {n : ℕ} {f : Sample (n + 1) → ℝ} (hf : bounded f)
    {B : Set PlanarPoint} (hB : MeasurableSet B)
    {C : Set PlanarPoint} (hC : MeasurableSet C) (hsub : C ⊆ B) (a b : ℝ)
    (ha : ∀ v, (∀ j, v j ∉ B) → a ≤ f v)
    (hb : ∀ i : Fin (n + 1), ∀ x ∈ C, b ≤ ∫ v, share B f (insertPoint i x v) ∂law n) :
    (1 - μ.real B) ^ (n + 1) * a + (n + 1 : ℝ) * (μ.real C * b) ≤
      ∫ v, f v ∂law (n + 1) := by
  let s : Set (Sample (n + 1)) := univ.pi fun _ => Bᶜ
  have hs : MeasurableSet s := MeasurableSet.pi countable_univ fun _ _ => hB.compl
  have h0 : bounded (s.indicator f) := by
    refine ⟨hf.1.indicator hs, fun v => ?_⟩
    by_cases h : v ∈ s <;> simp [h, hf.2 v]
  have hzero := void_expectation h0 hB a (by
    intro v hv
    rw [indicator_of_mem (show v ∈ s from fun j _ => hv j)]
    exact ha v hv)
  let g (i : Fin (n + 1)) (v : Sample (n + 1)) :=
    B.indicator (fun _ => (1 : ℝ)) (v i) * share B f v
  have hg (i) : bounded (g i) := by
    have hm := hf.shareBound hB
    refine ⟨((measurable_const.indicator hB).comp (measurable_pi_apply i)).mul hm.1, fun v => ?_⟩
    by_cases h : v i ∈ B <;> simp [g, h, hm.2 v]
  have hg' (i) : μ.real C * b ≤ ∫ v, g i v ∂law (n + 1) := by
    apply local_expectation (hg i) i hC
    intro x hx
    simpa [g, insertPoint, hsub hx] using hb i x hx
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hg' i
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_succ,
    ← integral_finsetSum _ (fun i _ => (hg i).intg)] at hsum
  refine (add_le_add hzero hsum).trans ?_
  rw [← integral_add h0.intg (integrable_finsetSum _ fun i _ => (hg i).intg)]
  apply integral_mono (h0.intg.add (integrable_finsetSum _ fun i _ => (hg i).intg)) hf.intg
  intro v
  change s.indicator f v + ∑ i, g i v ≤ f v
  by_cases h : v ∈ s
  · have he (i) : v i ∉ B := h i (mem_univ _)
    simp [h, g, he]
  rw [indicator_of_notMem h, zero_add]
  unfold g
  rw [← Finset.sum_mul]
  change countIn B v * share B f v ≤ _
  apply (mul_le_mul_of_nonneg_right (le_max_right 1 _) ((hf.shareBound hB).2 v).1).trans
  rw [share, mul_div_cancel₀ _ (ne_of_gt (lt_max_of_lt_left zero_lt_one))]

private lemma count_insert {n : ℕ} {B : Set PlanarPoint} (i : Fin (n + 1))
    {x : PlanarPoint} (hx : x ∈ B) (v : Sample n) :
    countIn B (insertPoint i x v) = 1 + countIn B v := by
  unfold countIn insertPoint
  rw [Fin.sum_univ_succAbove _ i]
  simp [hx]

private lemma count_empty {n : ℕ} {B : Set PlanarPoint} {v : Sample n} (h : ∀ i, v i ∉ B) :
    countIn B v = 0 := by simp [countIn, h]

private lemma deficit_insert {n : ℕ} (i : Fin (n + 1)) (x : PlanarPoint) (r : ℝ)
    (v : Sample n) :
    deficit (insertPoint i x v) r i = max 0 (2 - countIn (ball x r) v) := by
  classical
  let w := insertPoint i x v
  let A := Finset.univ.filter fun j => j ≠ i ∧ dist (w i) (w j) < r
  have he : (A.card : ℝ) = countIn (ball x r) v := by
    rw [← Finset.sum_boole (s := Finset.univ)
      (p := fun j => j ≠ i ∧ dist (w i) (w j) < r) (R := ℝ), Fin.sum_univ_succAbove _ i]
    simp [countIn, w, insertPoint, Fin.succAbove_ne, Set.indicator, dist_comm x]
  have hd : deficit w r i = ((2 - A.card : ℕ) : ℝ) := by unfold deficit A; congr 4
  rw [hd]
  rw [← he]
  rcases le_total A.card 2 with h | h
  · rw [Nat.cast_sub h, Nat.cast_ofNat, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]

private lemma triple_volume (x y z : PlanarPoint) {r : ℝ}
    (hy : y ∈ ball x r) (hz : z ∈ ball x r) :
    μ.real (ball x r ∪ ball y r ∪ ball z r) ≤ 23 / 10 * (Real.pi * r ^ 2) := by
  let A := ball x r
  let B := ball y r
  let C := ball z r
  have hr := (dist_nonneg.trans (mem_ball.mp hy).le)
  have hf : volume (A ∪ B) ≠ ⊤ :=
    (measure_union_lt_top measure_ball_ne_top.lt_top measure_ball_ne_top.lt_top).ne
  have h1 := measureReal_union_add_inter (μ := volume) (s := A) (t := B) measurableSet_ball
    measure_ball_ne_top measure_ball_ne_top
  have h2 := measureReal_union_add_inter (μ := volume) (s := A ∪ B) (t := C)
    measurableSet_ball hf measure_ball_ne_top
  have h3 := measureReal_mono (μ := volume)
    (show A ∩ C ⊆ (A ∪ B) ∩ C from fun _ h => ⟨Or.inl h.1, h.2⟩)
    (measure_ne_top_of_subset inter_subset_right measure_ball_ne_top)
  have h4 := lens x y (by rw [dist_comm]; exact hy)
  have h5 := lens x z (by rw [dist_comm]; exact hz)
  have hfin := (measure_union_lt_top hf.lt_top (measure_ball_ne_top (x := z) (r := r)).lt_top).ne
  apply (ENNReal.toReal_mono hfin (Measure.restrict_le_self _)).trans
  change volume.real (A ∪ B ∪ C) ≤ _
  unfold A B C at *
  linarith [disk_volume x hr, disk_volume y hr, disk_volume z hr]

private lemma inserted_triangle {n : ℕ} (i : Fin (n + 3)) (j : Fin (n + 2))
    (k : Fin (n + 1)) {x y z : PlanarPoint} {r : ℝ}
    (hy : y ∈ ball x r) (hz : z ∈ ball x r ∩ ball y r)
    {v : Sample n} (hv : ∀ l, v l ∉ ball x r ∪ ball y r ∪ ball z r) :
    triangle (insertPoint i x (insertPoint j y (insertPoint k z v))) r i := by
  let b := i.succAbove j
  let c := i.succAbove (j.succAbove k)
  let s : Finset (Fin (n + 3)) := {i, b, c}
  let w := insertPoint i x (insertPoint j y (insertPoint k z v))
  have hbi : b ≠ i := Fin.succAbove_ne _ _
  have hci : c ≠ i := Fin.succAbove_ne _ _
  have hcb : c ≠ b := i.succAbove_right_injective.ne (Fin.succAbove_ne _ _)
  have hi : w i = x := by simp [w, insertPoint]
  have hb : w b = y := by simp [w, b, insertPoint]
  have hc : w c = z := by simp [w, c, insertPoint]
  have hout (l) (hl : l ∉ s) : w l ∉ ball x r ∪ ball y r ∪ ball z r := by
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (show l ≠ i by rintro rfl; simp [s] at hl)
    obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq (show a ≠ j by rintro rfl; simp [s, b] at hl)
    obtain ⟨e, rfl⟩ := Fin.exists_succAbove_eq (show d ≠ k by rintro rfl; simp [s, c] at hl)
    simpa [w, insertPoint] using hv e
  refine ⟨s, by simp [s, hbi.symm, hci.symm, hcb.symm], by simp [s], ?_⟩
  intro a ha l hla
  change dist (w a) (w l) < r ↔ l ∈ s
  constructor
  · intro h
    by_contra hl
    apply hout l hl
    rw [dist_comm] at h
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact Or.inl (Or.inl (hi ▸ h : dist (w l) x < r))
    · exact Or.inl (Or.inr (hb ▸ h : dist (w l) y < r))
    · exact Or.inr (hc ▸ h : dist (w l) z < r)
  · intro hl
    have h₁ := mem_ball.mp hy
    have h₂ := mem_ball.mp hz.1
    have h₃ := mem_ball.mp hz.2
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at ha hl
    rcases ha with ha | ha | ha <;> rcases hl with hl | hl | hl <;>
      rw [ha, hl] <;> rw [ha, hl] at hla <;>
      first | exact (hla rfl).elim |
        simp only [hi, hb, hc]; first | assumption | rwa [dist_comm]

private noncomputable def kernel (n : ℕ) (p : ℝ) :=
  (1 - p) ^ (n + 2) + (n + 2 : ℝ) * (p * ((1 - p) ^ (n + 1) * (1 / 2) +
    (n + 1 : ℝ) * (7 / 20 * p * ((1 - 23 / 10 * p) ^ n * (1 / 6)))))

private lemma interior_expectation {n : ℕ} (i : Fin (n + 3)) (x : PlanarPoint) {r : ℝ}
    (hr : 0 < r) (hx : ball x r ⊆ unitSquare) (hp : 23 / 10 * (Real.pi * r ^ 2) ≤ 1) :
    kernel n (Real.pi * r ^ 2) ≤
      ∫ v, credit (insertPoint i x v) r i ∂law (n + 2) := by
  let p := Real.pi * r ^ 2
  let B := ball x r
  let f (v : Sample (n + 2)) := credit (insertPoint i x v) r i
  have hf : bounded f :=
    bounded.insert (f := fun w => credit w r i)
      ⟨measurable_credit id _ (fun j => measurable_pi_apply j) measurable_const i,
        fun _ => credit_bounds _ _ _⟩ i x
  have hB : MeasurableSet B := measurableSet_ball
  have hμ : μ.real B = p := by
    rw [show μ = volume.restrict unitSquare from rfl, measureReal_restrict_apply hB,
      inter_eq_self_of_subset_left hx]
    exact disk_volume x hr.le
  have hzero (v : Sample (n + 2)) (h : ∀ j, v j ∉ B) : 1 ≤ f v := by
    unfold f credit
    rw [deficit_insert, count_empty h]
    unfold bonus
    split <;> norm_num
  let a := (1 - 23 / 10 * p) ^ n * (1 / 6)
  have ha : 0 ≤ a := mul_nonneg (pow_nonneg (sub_nonneg.mpr hp) _) (by norm_num)
  have hfirst (j : Fin (n + 2)) (y : PlanarPoint) (hy : y ∈ B) :
      (1 - p) ^ (n + 1) * (1 / 2) + (n + 1 : ℝ) * (7 / 20 * p * a) ≤
        ∫ v, share B f (insertPoint j y v) ∂law (n + 1) := by
    let g (v : Sample (n + 1)) := share B f (insertPoint j y v)
    have hg : bounded g := (hf.shareBound hB).insert j y
    have hg0 (v : Sample (n + 1)) (h : ∀ k, v k ∉ B) : 1 / 2 ≤ g v := by
      unfold g share f credit
      rw [deficit_insert, count_insert j hy, count_empty h]
      unfold bonus
      split <;> norm_num
    let C := B ∩ ball y r
    have hC : MeasurableSet C := hB.inter measurableSet_ball
    have hμC : 7 / 20 * p ≤ μ.real C := by
      rw [show μ = volume.restrict unitSquare from rfl, measureReal_restrict_apply hC,
        inter_eq_self_of_subset_left (show C ⊆ unitSquare from inter_subset_left.trans hx)]
      exact lens x y (by rw [dist_comm]; exact hy)
    have hsecond (k : Fin (n + 1)) (z : PlanarPoint) (hz : z ∈ C) :
        a ≤ ∫ v, share B g (insertPoint k z v) ∂law n := by
      let U := B ∪ ball y r ∪ ball z r
      have hU : MeasurableSet U := (hB.union measurableSet_ball).union measurableSet_ball
      have hvol : μ.real U ≤ 23 / 10 * p := triple_volume x y z hy hz.1
      have hav : a ≤ (1 - μ.real U) ^ n * (1 / 6) := by
        unfold a
        have hpos : 0 ≤ 1 - 23 / 10 * p := sub_nonneg.mpr hp
        gcongr
      refine hav.trans (void_expectation ((hg.shareBound hB).insert k z) hU _ ?_)
      intro v hv
      have ht := inserted_triangle i j k hy hz hv
      have he : ∀ l, v l ∉ B := fun l h => hv l (Or.inl (Or.inl h))
      unfold share g share f credit bonus
      rw [triangle_zero ht, ite_eq_left ht, count_insert j hy, count_insert k hz.1, count_empty he]
      norm_num
    have hh := expand_expectation hg hB hC inter_subset_left _ _ hg0 hsecond
    rw [hμ] at hh
    exact le_trans (by gcongr) hh
  have hh := expand_expectation hf hB hB (Subset.refl _) _ _ hzero hfirst
  rw [hμ, mul_one, Nat.cast_succ, show (n : ℝ) + 1 + 1 = n + 2 by ring] at hh
  exact hh

private lemma inner_square {r : ℝ} (hr : 0 ≤ r) (hs : r < 1 / 2) :
    ∃ S : Set PlanarPoint, MeasurableSet S ∧ μ.real S = (1 - 2 * r) ^ 2 ∧
      ∀ x ∈ S, ball x r ⊆ unitSquare := by
  let s : ℝ := 1 - 2 * r
  have hs0 : 0 < s := by unfold s; linarith
  let c : PlanarPoint := WithLp.toLp 2 fun _ => r
  let S : Set PlanarPoint := (fun x => x + -c) ⁻¹' ((fun y => s⁻¹ • y) ⁻¹' unitSquare)
  have hU : MeasurableSet unitSquare := by
    have he : unitSquare = ⋂ i : Fin 2, (fun p : PlanarPoint => p i) ⁻¹' Icc 0 1 := by
      ext; simp [unitSquare]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      (show Continuous fun p : PlanarPoint => p i by fun_prop).measurable measurableSet_Icc
  have hm : MeasurableSet S :=
    (show Continuous fun x : PlanarPoint => s⁻¹ • (x + -c) by fun_prop).measurable hU
  have hu (x : PlanarPoint) (hx : x ∈ S) (i : Fin 2) : r ≤ x i ∧ x i ≤ 1 - r := by
    have hxi := hx i
    simp only [mem_Icc, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul, c] at hxi
    have e : x i + -r = s * (s⁻¹ * (x i + -r)) := by field_simp
    have h0 := mul_nonneg hs0.le hxi.1
    have h1 := mul_le_mul_of_nonneg_left hxi.2 hs0.le
    rw [← e] at h0 h1
    unfold s at h1
    constructor <;> linarith
  have hsub : S ⊆ unitSquare := fun x hx i =>
    ⟨hr.trans (hu x hx i).1, (hu x hx i).2.trans (sub_le_self _ hr)⟩
  have hvol : volume unitSquare = 1 := by
    have h : μ univ = 1 := measure_univ
    rwa [show μ = volume.restrict unitSquare from rfl, Measure.restrict_apply_univ] at h
  refine ⟨S, hm, ?_, ?_⟩
  · rw [show μ = volume.restrict unitSquare from rfl, measureReal_restrict_apply hm,
      inter_eq_self_of_subset_left hsub, measureReal_def]
    change (volume ((fun x => x + -c) ⁻¹' ((fun y => s⁻¹ • y) ⁻¹' unitSquare))).toReal = _
    rw [measure_preimage_add_right, Measure.addHaar_preimage_smul _ (inv_ne_zero hs0.ne'),
      finrank_euclideanSpace_fin, hvol, mul_one, inv_pow, inv_inv,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (sq_nonneg _)]
  · intro x hx y hy i
    have h := (PiLp.dist_apply_le y x i).trans_lt (mem_ball.mp hy)
    rw [Real.dist_eq, abs_lt] at h
    have hb := hu x hx i
    constructor <;> linarith

private lemma finite_profile (n : ℕ) (t : ℝ) (ht : 0 < t)
    (hs : t / Real.sqrt (↑(n + 3 : ℕ)) < 1 / 2)
    (hp : 23 / 10 * (Real.pi * (t / Real.sqrt (↑(n + 3 : ℕ))) ^ 2) ≤ 1) :
    (1 - 2 * (t / Real.sqrt (↑(n + 3 : ℕ)))) ^ 2 *
      kernel n (Real.pi * (t / Real.sqrt (↑(n + 3 : ℕ))) ^ 2) ≤ meanProfile (n + 3) t := by
  let r := t / Real.sqrt (↑(n + 3 : ℕ))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨S, hS, he, hx⟩ := inner_square hr.le hs
  let f (i : Fin (n + 3)) (v : Sample (n + 3)) := credit v r i
  have hf (i) : bounded (f i) :=
    ⟨measurable_credit id _ (fun j => measurable_pi_apply j) measurable_const i,
      fun _ => credit_bounds _ _ _⟩
  have h (i) := local_expectation (hf i) i hS (kernel n (Real.pi * r ^ 2))
    (fun x h => interior_expectation i x hr (hx x h) hp)
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, he,
    ← integral_finsetSum _ fun i _ => (hf i).intg] at hl
  unfold meanProfile profile
  rw [integral_div, le_div_iff₀ (by positivity), mul_comm]
  exact hl

open Real

private noncomputable def density (t : ℝ) :=
  exp (-π * t ^ 2) + π / 2 * (t ^ 2 * exp (-π * t ^ 2)) +
    7 / 120 * π ^ 2 * (t ^ 4 * exp (-(23 / 10 * π) * t ^ 2))

private lemma kernel_limit (u : ℝ) :
    Tendsto (fun n : ℕ => kernel n (u / (↑(n + 3 : ℕ)))) atTop
      (nhds (exp (-u) + u * (exp (-u) * (1 / 2) +
        7 / 20 * u * (exp (-(23 / 10 * u)) * (1 / 6))))) := by
  let p (n : ℕ) := u / (↑(n + 3 : ℕ))
  have hz : Tendsto p atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
  have hu : Tendsto (fun n : ℕ => n * p n) atTop (nhds u) := by
    have h := (tendsto_const_nhds (x := u)).sub (hz.const_mul 3)
    rw [mul_zero, sub_zero] at h
    apply h.congr'
    filter_upwards with n
    dsimp [p]
    push_cast
    field_simp
    ring
  have hv (a : ℝ) : Tendsto (fun n => (1 - a * p n) ^ n) atTop (nhds (exp (-(a * u)))) := by
    simp only [sub_eq_add_neg]
    apply tendsto_one_add_pow_exp_of_tendsto
    convert (hu.const_mul a).neg using 1
    ext n
    ring
  have hpow (m : ℕ) : Tendsto (fun n => (1 - p n) ^ (n + m)) atTop (nhds (exp (-u))) := by
    simpa [pow_add] using (hv 1).mul (((tendsto_const_nhds (x := (1 : ℝ))).sub hz).pow m)
  have hm (a : ℝ) : Tendsto (fun n : ℕ => ((n : ℝ) + a) * p n) atTop (nhds u) := by
    simpa [add_mul] using hu.add (hz.const_mul a)
  apply ((hpow 2).add ((hm 2).mul (((hpow 1).mul_const (1 / 2)).add
    (((hm 1).const_mul (7 / 20)).mul ((hv (23 / 10)).mul_const (1 / 6)))))).congr'
  filter_upwards with n
  change _ = kernel n (p n)
  unfold kernel
  ring

private lemma profile_limit_lower {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => min (meanProfile (n + 3) t) (density t)) atTop
      (nhds (density t)) := by
  let r (n : ℕ) := t / √(↑(n + 3 : ℕ))
  have hz : Tendsto r atTop (nhds 0) := tendsto_const_nhds.div_atTop
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)))
  have hk : Tendsto (fun n => (1 - 2 * r n) ^ 2 * kernel n (π * r n ^ 2))
      atTop (nhds (density t)) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hz.const_mul 2)).pow 2).mul
      (kernel_limit (π * t ^ 2))
    convert h using 1
    · ext n
      dsimp [r]
      rw [div_pow, sq_sqrt (by positivity), mul_div_assoc]
    · unfold density
      rw [show -(23 / 10 * π) * t ^ 2 = -(23 / 10 * (π * t ^ 2)) by ring,
        show -π * t ^ 2 = -(π * t ^ 2) by ring]
      ring_nf
  have hmin := hk.min (tendsto_const_nhds (x := density t))
  rw [min_self] at hmin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin tendsto_const_nhds ?_
    (.of_forall fun _ => min_le_right _ _)
  have hp := ((hz.pow 2).const_mul π).const_mul (23 / 10)
  filter_upwards [hz.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hp.eventually (gt_mem_nhds (show 23 / 10 * (π * (0 : ℝ) ^ 2) < 1 by norm_num))] with n h₁ h₂
  exact min_le_min (finite_profile n t ht h₁ h₂.le) le_rfl

private lemma moment_integrable {b : ℝ} (hb : 0 < b) (n : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ n * exp (-b * x ^ 2)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (n : ℝ))
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  simpa only [rpow_natCast] using h

private lemma moment {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ n * exp (-b * x ^ 2) =
      b ^ (-((n : ℝ) + 1) / 2) * (1 / 2) * Gamma (((n : ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (n : ℝ)) two_pos
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hb
  simpa only [rpow_two, rpow_natCast] using h

private lemma gamma_three_halves : Gamma (3 / 2) = √π / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
  ring

private lemma second_moment {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * exp (-b * x ^ 2) = √π / (4 * (b * √b)) := by
  have h : ∫ x in Ioi (0 : ℝ), x ^ 2 * exp (-b * x ^ 2) =
      b ^ (-(((2 : ℕ) : ℝ) + 1) / 2) * (1 / 2) * Gamma ((((2 : ℕ) : ℝ) + 1) / 2) := moment hb 2
  rw [h, show (-(((2 : ℕ) : ℝ) + 1) / 2) = -(1 + 1 / 2) by norm_num,
    show ((((2 : ℕ) : ℝ) + 1) / 2) = 3 / 2 by norm_num, gamma_three_halves, rpow_neg hb.le,
    rpow_add hb, rpow_one, ← sqrt_eq_rpow]
  have : 0 < √b := sqrt_pos.mpr hb
  field_simp
  ring

private lemma fourth_moment {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x ^ 4 * exp (-b * x ^ 2) = 3 * √π / (8 * (b ^ 2 * √b)) := by
  have h : ∫ x in Ioi (0 : ℝ), x ^ 4 * exp (-b * x ^ 2) =
      b ^ (-(((4 : ℕ) : ℝ) + 1) / 2) * (1 / 2) * Gamma ((((4 : ℕ) : ℝ) + 1) / 2) := moment hb 4
  rw [h, show (-(((4 : ℕ) : ℝ) + 1) / 2) = -(2 + 1 / 2) by norm_num,
    show ((((4 : ℕ) : ℝ) + 1) / 2) = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
    gamma_three_halves, rpow_neg hb.le, rpow_add hb, rpow_two, ← sqrt_eq_rpow]
  have : 0 < √b := sqrt_pos.mpr hb
  field_simp
  ring

private lemma density_integrable : IntegrableOn density (Ioi 0) := by
  have h0 := (integrable_exp_neg_mul_sq pi_pos).integrableOn (s := Ioi 0)
  have h2 := (moment_integrable pi_pos 2).const_mul (π / 2)
  have h4 := (moment_integrable (show 0 < 23 / 10 * π by positivity) 4).const_mul
    (7 / 120 * π ^ 2)
  exact (h0.add h2).add h4

private lemma density_nonneg (t : ℝ) : 0 ≤ density t := by
  unfold density
  positivity

private lemma density_integral : (6277 : ℝ) / 10000 < ∫ t in Ioi 0, density t := by
  have h0 := (integrable_exp_neg_mul_sq pi_pos).integrableOn (s := Ioi 0)
  have hc : 0 < 23 / 10 * π := by positivity
  have h2 := (moment_integrable pi_pos 2).const_mul (π / 2)
  have h4 := (moment_integrable hc 4).const_mul (7 / 120 * π ^ 2)
  have he : ∫ t in Ioi 0, density t =
      (∫ t in Ioi 0, exp (-π * t ^ 2)) +
        π / 2 * (∫ t in Ioi 0, t ^ 2 * exp (-π * t ^ 2)) +
        7 / 120 * π ^ 2 * (∫ t in Ioi 0, t ^ 4 * exp (-(23 / 10 * π) * t ^ 2)) := by
    have h02 : IntegrableOn
        (fun t => exp (-π * t ^ 2) + π / 2 * (t ^ 2 * exp (-π * t ^ 2))) (Ioi 0) := h0.add h2
    unfold density
    rw [integral_add h02 h4, integral_add h0 h2, integral_const_mul, integral_const_mul]
  rw [he, integral_gaussian_Ioi, second_moment pi_pos, fourth_moment hc, div_self pi_pos.ne',
    sqrt_one, sqrt_mul (by norm_num : (0 : ℝ) ≤ 23 / 10)]
  have hp : 0 < √π := sqrt_pos.mpr pi_pos
  have hs : 0 < √(23 / 10 : ℝ) := by positivity
  have hs' : √(23 / 10 : ℝ) < 152 / 100 := by
    rw [sqrt_lt' (by norm_num)]
    norm_num
  have hv : π / 2 * (√π / (4 * (π * √π))) +
      7 / 120 * π ^ 2 * (3 * √π / (8 * ((23 / 10 * π) ^ 2 * (√(23 / 10) * √π)))) =
      1 / 8 + 21 / (960 * ((23 / 10) ^ 2 * √(23 / 10))) := by
    field_simp
    ring
  have hb : 27 / 10000 < (21 : ℝ) / (960 * ((23 / 10) ^ 2 * √(23 / 10))) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  linarith

private lemma meanProfile_nonneg (n : ℕ) (t : ℝ) : 0 ≤ meanProfile n t :=
  integral_nonneg fun v => (profile_bounds v t).1

private lemma meanProfile_integrable (n : ℕ) (R : ℝ) : Integrable (meanProfile n) (window R) := by
  have hI := profile_integrable ((law n).prod (window R)) (fun p : Sample n × ℝ => p.1) Prod.snd
    (fun i => (measurable_pi_apply i).comp measurable_fst) measurable_snd
  exact hI.integral_prod_right

private lemma lower_profile : ∃ R : ℝ, 0 ≤ R ∧
    ∀ᶠ n in atTop, (6277 : ℝ) / 10000 ≤ ∫ t, meanProfile n t ∂window R := by
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 density_integrable tendsto_id
  obtain ⟨R, hRgt, hR⟩ := ((hlim.eventually (lt_mem_nhds density_integral)).and
    (eventually_ge_atTop 0)).exists
  rw [id, intervalIntegral.integral_of_le hR] at hRgt
  refine ⟨R, hR, ?_⟩
  have hd : Integrable density (window R) := density_integrable.mono_set Ioc_subset_Ioi_self
  let g (n : ℕ) (t : ℝ) := min (meanProfile (n + 3) t) (density t)
  have hgi (n : ℕ) : Integrable (g n) (window R) := (meanProfile_integrable (n + 3) R).inf hd
  have hg : Tendsto (fun n => ∫ t, g n t ∂window R) atTop (nhds (∫ t, density t ∂window R)) := by
    refine tendsto_integral_of_dominated_convergence density (fun n => (hgi n).aestronglyMeasurable)
      hd (fun n => .of_forall fun t => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (meanProfile_nonneg _ _) (density_nonneg _))]
      exact min_le_right _ _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact profile_limit_lower ht.1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg.eventually (lt_mem_nhds hRgt))
  refine eventually_atTop.mpr ⟨N + 3, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
  exact (hN m (by omega)).le.trans
    (integral_mono (hgi m) (meanProfile_integrable _ R) fun t => min_le_left _ _)

end Helpers

/-- **Gaudio–Jaillet lower bound for the BHH constant.** The Beardwood–Halton–Hammersley
constant $\beta_2$ of the unit square satisfies $0.6277 \le \beta_2$.

Source: Gaudio and Jaillet, An improved lower bound for the Traveling Salesman constant. -/
public theorem gaudioJaillet2020LowerBound_holds : gaudioJaillet2020LowerBound := by
  obtain ⟨R, hR, h⟩ := lower_profile
  exact profile_reduction R hR h

end MathlibExt.Probability.BeardwoodHaltonHammersleyConstantWanted
