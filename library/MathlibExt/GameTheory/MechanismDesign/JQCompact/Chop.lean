/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.HullChop
public import MathlibExt.GameTheory.MechanismDesign.JQCompact.Curves
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section

/-! # The compactness layer for the intercept-raising / chopping family

The Case I.1 family of the source: buyers `i : Fin n` with base curves `rᵢ` and knots
`aᵢ ∈ (0, 1)`, a special buyer with endpoint revenue `r₀`, and parameters `xᵢ = (cᵢ, dᵢ)`: raise
the intercept of `rᵢ` to `cᵢ` and move `dᵢ` of endpoint revenue to the special buyer
(`hullChop rᵢ aᵢ cᵢ dᵢ`, public `HullChop`). The instance at `x` is
`chopLaws x = Fin.cons (valueLaw of (r₀ + ∑ dᵢ)(1 - q)) (i ↦ valueLaw (hullChop rᵢ aᵢ cᵢ dᵢ))`,
a family of probability measures.

* `continuous_chopLaws`: every component is weakly continuous in `x` (convergence of the laws
  against bounded continuous functions, `continuous_valueLawPM`).
* `ChopFeasible x`: constraint (C0) at every finite price, `∫ anonymousReceipt p ≤ 1` for every
  real `p > 1` against `Measure.pi (chopLaws x)`. Nothing is required at the price `∞` (the endpoint
  revenues): `chopFeasible_bound` derives `r₀ + ∑ dᵢ ≤ 1` from finite prices.
* `isClosed_chopFeasible`: the feasible parameters form a closed set.
* `chopFeasible_bound`: a feasible parameter with `cᵢ ≥ 0`, `dᵢ ≥ 0` has `r₀ + ∑ dᵢ ≤ 1` and
  `cᵢ ≤ 1 + dᵢ/(1 - aᵢ)`, from the receipts of single buyers at high finite prices
  (`mul_real_Ici_le_integral_anonymousReceipt`).
* `isCompact_chopAdmissible`, `exists_lexMax_chop`: the admissible feasible parameters
  `{rᵢ(0) ≤ cᵢ, 0 ≤ dᵢ ≤ cᵢ, (C0)}` lie in a compact box and are closed, so if nonempty they
  contain a maximizer of the continuous potential `(r₀ + ∑ cᵢ, r₀ + ∑ dᵢ)` in lexicographic order.
  This maximizes over parameters; it does not claim that any revenue is attained.

The compactness and existence theorems assume `r₀ ≥ 0`, continuous base curves on `[0, 1]`
nonnegative at both endpoints, and `0 < aᵢ < 1`.
Criticality of the maximizer, the Lemma 6 property (an open condition) and the objective are
not claimed here.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, §4.3 (proof of Lemma 7, Case I.1).
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.JQCompact

/-! ### One curve -/

section Curve

variable {r : ℝ → ℝ} {a : ℝ}

/-- For a curve `r` continuous on `[0, 1]` and fixed `y ∈ [0, 1]`, the map `c ↦ interceptHull r
c y` is continuous. -/
theorem continuous_interceptHull_param (hc : ContinuousOn r (Icc 0 1)) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) :
    Continuous fun c => interceptHull r c y := by
  refine (LipschitzWith.of_dist_le_mul fun c c' => ?_).continuous (K := 1)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  exact abs_interceptHull_sub_le hc hy

/-- **Continuity in the parameters.** For `r` continuous on `[0, 1]`, `a ∈ [0, 1]`, and fixed `y
∈ [0, 1]`, the map `p : ℝ × ℝ ↦ hullChop r a p.1 p.2 y` is continuous. -/
theorem continuous_hullChop_param (hc : ContinuousOn r (Icc 0 1)) (ha : a ∈ Icc (0 : ℝ) 1)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    Continuous fun cd : ℝ × ℝ => hullChop r a cd.1 cd.2 q := by
  simp only [hullChop_apply]
  have h1 : min q a ∈ Icc (0 : ℝ) 1 := ⟨le_min hq.1 ha.1, (min_le_right _ _).trans ha.2⟩
  have h2 : a ∈ Icc (0 : ℝ) 1 := ha
  have k1 : Continuous fun cd : ℝ × ℝ => interceptHull r cd.1 (min q a) :=
    (continuous_interceptHull_param hc h1).comp continuous_fst
  have k2 : Continuous fun cd : ℝ × ℝ => interceptHull r cd.1 a :=
    (continuous_interceptHull_param hc h2).comp continuous_fst
  exact Continuous.min (k1.sub continuous_snd)
    (((k2.sub continuous_snd).mul continuous_const).div_const _)

/-- For `r` continuous on `[0, 1]` and any `c : ℝ`, `interceptHull r c` is continuous on `(0,
1)`. -/
theorem continuousOn_interceptHull_Ioo (hc : ContinuousOn r (Icc 0 1)) (c : ℝ) :
    ContinuousOn (interceptHull r c) (Ioo 0 1) := by
  have := (concaveOn_interceptHull (c := c) hc).continuousOn_interior
  rwa [interior_Icc] at this

/-- **Continuity on `(0, 1)`.** For `r` continuous on `[0, 1]`, `a ∈ (0, 1)`, and any `c, d :
ℝ`, `hullChop r a c d` is continuous on `(0, 1)`. -/
theorem continuousOn_hullChop (hc : ContinuousOn r (Icc 0 1)) (ha : a ∈ Ioo (0 : ℝ) 1)
    (c d : ℝ) : ContinuousOn (hullChop r a c d) (Ioo 0 1) := by
  have hmaps : MapsTo (fun q => min q a) (Ioo (0 : ℝ) 1) (Ioo 0 1) := fun q hq =>
    ⟨lt_min hq.1 ha.1, (min_le_right _ _).trans_lt ha.2⟩
  have k1 : ContinuousOn (fun q => interceptHull r c (min q a)) (Ioo 0 1) :=
    (continuousOn_interceptHull_Ioo hc c).comp (continuous_id.min continuous_const).continuousOn
      hmaps
  have : hullChop r a c d = fun q =>
      min (interceptHull r c (min q a) - d) ((interceptHull r c a - d) * (1 - q) / (1 - a)) :=
    funext fun q => hullChop_apply r a c d q
  rw [this]
  exact ContinuousOn.inf (k1.sub continuousOn_const)
    ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div_const _)

/-- For `r` continuous on `[0, 1]`, `0 ≤ r 1`, `0 < a < 1`, `0 ≤ d` and `0 ≤ u ≤ a`, one has
`hullChop r a c d u ≥ (1 - u) * c - d / (1 - a)`. -/
theorem hullChop_ge (hc : ContinuousOn r (Icc 0 1)) (h1 : 0 ≤ r 1) (ha : a ∈ Ioo (0 : ℝ) 1)
    {c d : ℝ} (hd : 0 ≤ d) {u : ℝ} (hu0 : 0 ≤ u) (hua : u ≤ a) :
    (1 - u) * c - d / (1 - a) ≤ hullChop r a c d u := by
  have h1a : 0 < 1 - a := by linarith [ha.2]
  -- concavity between `(0, c)` and `(1, r 1)`: `interceptHull r c y ≥ (1 - y) c` on `[0, 1]`
  have hlow : ∀ y ∈ Icc (0 : ℝ) 1, (1 - y) * c ≤ interceptHull r c y := by
    intro y hy
    have hconc := (concaveOn_interceptHull (c := c) hc).2
      (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
      (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) (show 0 ≤ 1 - y by linarith [hy.2]) hy.1
      (by ring : (1 - y) + y = 1)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hconc
    have hz := le_interceptHull_zero (c := c) hc
    have ho := le_interceptHull (c := c) hc (q := 1) ⟨zero_le_one, le_rfl⟩
    have hy1 : 0 ≤ 1 - y := by linarith [hy.2]
    have e1 := mul_le_mul_of_nonneg_left hz hy1
    have e2 := mul_nonneg hy.1 (h1.trans ho)
    linarith
  rw [hullChop_apply, min_eq_left hua, le_min_iff]
  have hu1 : u ≤ 1 := hua.trans ha.2.le
  have hla := hlow a ⟨ha.1.le, ha.2.le⟩
  have hlu := hlow u ⟨hu0, hu1⟩
  have hdd : d ≤ d / (1 - a) := by
    rw [le_div_iff₀ h1a]; nlinarith [ha.1]
  constructor
  · linarith
  · rw [le_div_iff₀ h1a]
    have h1u : 0 ≤ 1 - u := by linarith
    have : (1 - a) * c - d ≤ interceptHull r c a - d := by linarith
    have hm := mul_le_mul_of_nonneg_right this h1u
    have e : ((1 - u) * c - d / (1 - a)) * (1 - a) = (1 - u) * c * (1 - a) - d := by
      field_simp
    rw [e]
    nlinarith [mul_nonneg hd hu0]

end Curve

/-! ### High-price receipts of one buyer -/

/-- If `s` is a.e.-measurable for `quantileLaw`, `0 < σ`, `0 < δ ≤ 1`, and `s u ≥ σ` for every
`0 < u ≤ δ`, then at every price `p ≥ σ / δ` the value law of `s` sells with probability at
least `σ / p`. -/
theorem le_mul_valueLaw_real_Ici {s : ℝ → ℝ} (hs : AEMeasurable s quantileLaw) {σ δ : ℝ}
    (hσ : 0 < σ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (hlow : ∀ u ∈ Ioc 0 δ, σ ≤ s u) {p : ℝ}
    (hp : σ / δ ≤ p) : σ ≤ p * (valueLaw s).real (Ici p) := by
  have hp0 : 0 < p := lt_of_lt_of_le (div_pos hσ hδ.1) hp
  have hσp : σ / p ≤ δ := by
    rw [div_le_iff₀ hp0]; rw [div_le_iff₀ hδ.1] at hp; linarith
  have hsub : Ioc 0 (σ / p) ⊆ (fun u => s u / u) ⁻¹' Ici p := by
    intro u hu
    have hu0 := hu.1
    simp only [mem_preimage, mem_Ici]
    rw [le_div_iff₀ hu0]
    have h1 := hlow u ⟨hu0, hu.2.trans hσp⟩
    have h2 : p * u ≤ σ := by
      have := hu.2; rw [le_div_iff₀ hp0] at this; linarith
    linarith
  have hmeas : AEMeasurable (fun u => s u / u) quantileLaw := hs.div aemeasurable_id
  have hval : (valueLaw s).real (Ici p) = quantileLaw.real ((fun u => s u / u) ⁻¹' Ici p) := by
    unfold valueLaw
    rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hmeas measurableSet_Ici]
  have hq : quantileLaw.real (Ioc 0 (σ / p)) = σ / p := by
    have hle : σ / p ≤ 1 := hσp.trans hδ.2
    rw [quantileLaw, measureReal_def, Measure.restrict_apply measurableSet_Ioc,
      Ioc_inter_Ioc, max_self, min_eq_left hle, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (div_pos hσ hp0).le]
  have hmono : quantileLaw.real (Ioc 0 (σ / p)) ≤
      quantileLaw.real ((fun u => s u / u) ⁻¹' Ici p) := measureReal_mono hsub
  rw [hval]
  rw [hq] at hmono
  have := mul_le_mul_of_nonneg_left hmono hp0.le
  rwa [mul_div_cancel₀ _ hp0.ne'] at this

/-- **The receipt of a common price is at least that of any single buyer.** For independent
probability laws `μ` and `p ≥ 0`, `p Pr[vⱼ ≥ p] ≤ ∫ anonymousReceipt p ∂(Measure.pi μ)`. -/
theorem mul_real_Ici_le_integral_anonymousReceipt {m : ℕ} (μ : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (j : Fin m) {p : ℝ} (hp : 0 ≤ p) :
    p * (μ j).real (Ici p) ≤ ∫ v, anonymousReceipt p v ∂Measure.pi μ := by
  classical
  rw [expectedAnonymousRevenue_eq]
  have hc : (μ j).real (Ici p) = 1 - (μ j).real (Iio p) := by
    rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
  have hprod : ∏ i, (μ i).real (Iio p) ≤ (μ j).real (Iio p) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact mul_le_of_le_one_right measureReal_nonneg
      (Finset.prod_le_one₀ (fun _ _ => measureReal_nonneg) fun _ _ => measureReal_le_one)
  rw [hc]
  nlinarith

/-- Suppose independent buyer laws `μ` satisfy (C0) at every finite `p > 1`. If `μ j = valueLaw
s`, `s` is a.e.-measurable for `quantileLaw`, and `s u ≥ σ` for every `0 < u ≤ δ` for some `0 <
δ ≤ 1`, then `σ ≤ 1`. -/
theorem le_one_of_feasible {m : ℕ} (μ : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hfeas : ∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi μ ≤ 1) (j : Fin m) {s : ℝ → ℝ}
    (hs : AEMeasurable s quantileLaw) (hj : μ j = valueLaw s) {σ δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (hlow : ∀ u ∈ Ioc 0 δ, σ ≤ s u) : σ ≤ 1 := by
  by_contra h
  push Not at h
  have hσ : 0 < σ := by linarith
  set p := max (σ / δ) 2
  have hp1 : 1 < p := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  have h1 := le_mul_valueLaw_real_Ici hs hσ hδ hlow (le_max_left (σ / δ) 2)
  rw [← hj] at h1
  have h2 := mul_real_Ici_le_integral_anonymousReceipt μ j (by linarith : (0 : ℝ) ≤ p)
  linarith [hfeas p hp1]

/-! ### The family -/

section Family

variable {n : ℕ} (r : Fin n → ℝ → ℝ) (a : Fin n → ℝ) (r₀ : ℝ)

/-- The probability-measure family at parameters `x : Fin n → ℝ × ℝ`, setting buyer `0` to
`valueLawPM (fun q => (r₀ + ∑ i, (x i).2) * (1 - q))` and buyer `i.succ` to `valueLawPM
(hullChop (r i) (a i) (x i).1 (x i).2)`. -/
noncomputable def chopLaws (x : Fin n → ℝ × ℝ) : Fin (n + 1) → ProbabilityMeasure ℝ :=
  Fin.cons (valueLawPM fun q => (r₀ + ∑ i, (x i).2) * (1 - q))
    fun i => valueLawPM (hullChop (r i) (a i) (x i).1 (x i).2)

/-- Buyer `0` in `chopLaws r a r₀ x` has value law `valueLaw (fun q => (r₀ + ∑ i, (x i).2) * (1
- q))`. -/
theorem chopLaws_zero (x : Fin n → ℝ × ℝ) :
    (chopLaws r a r₀ x 0 : Measure ℝ) = valueLaw fun q => (r₀ + ∑ i, (x i).2) * (1 - q) := rfl

/-- Buyer `i.succ` in `chopLaws r a r₀ x` is the value law of `hullChop (r i) (a i) (x i).1 (x
i).2`. -/
theorem chopLaws_succ (x : Fin n → ℝ × ℝ) (i : Fin n) :
    (chopLaws r a r₀ x i.succ : Measure ℝ) = valueLaw (hullChop (r i) (a i) (x i).1 (x i).2) :=
  rfl

/-- Constraint (C0) at the parameters, at every finite price `p > 1`: the expected receipt of the
common posted price `p` is at most `1`. The price `∞` is not included. -/
def ChopFeasible (x : Fin n → ℝ × ℝ) : Prop :=
  ∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi (fun j => (chopLaws r a r₀ x j : Measure ℝ)) ≤ 1

/-- The set of parameter tuples `x : Fin n → ℝ × ℝ` with `r i 0 ≤ (x i).1`, `0 ≤ (x i).2 ≤ (x
i).1` for every `i`, and `ChopFeasible r a r₀ x`. -/
def chopAdmissible : Set (Fin n → ℝ × ℝ) :=
  {x | (∀ i, r i 0 ≤ (x i).1 ∧ 0 ≤ (x i).2 ∧ (x i).2 ≤ (x i).1) ∧ ChopFeasible r a r₀ x}

variable {r a}
variable (hc : ∀ i, ContinuousOn (r i) (Icc 0 1)) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
include hc ha

/-- For continuous curves `r i` on `[0, 1]` and `a i ∈ (0, 1)`, each component `x ↦ chopLaws r a
r₀ x j` is continuous in the weak topology on `ProbabilityMeasure ℝ`. -/
theorem continuous_chopLaws (j : Fin (n + 1)) : Continuous fun x => chopLaws r a r₀ x j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [chopLaws, Fin.cons_zero]
    exact continuous_valueLawPM
      (fun x => (by fun_prop : Measurable fun q : ℝ => (r₀ + ∑ i, (x i).2) * (1 - q)).aemeasurable)
      fun u _ => by fun_prop
  · simp only [chopLaws, Fin.cons_succ]
    refine continuous_valueLawPM (fun x => aemeasurable_of_continuousOn_Ioo
      (continuousOn_hullChop (hc i) (ha i) _ _)) fun u hu => ?_
    exact (continuous_hullChop_param (hc i) ⟨(ha i).1.le, (ha i).2.le⟩
      ⟨hu.1.le, hu.2.le⟩).comp (continuous_apply i)

/-- For continuous curves `r i` on `[0, 1]` and `a i ∈ (0, 1)`, the feasible parameter set `{x |
ChopFeasible r a r₀ x}` is closed. -/
theorem isClosed_chopFeasible : IsClosed {x | ChopFeasible r a r₀ x} := by
  exact isClosed_setOf_forall_integral_anonymousReceipt_le (continuous_chopLaws r₀ hc ha) 1 1

/-- **Box bound on feasible parameters.** For continuous `r i` on `[0, 1]` with `r i 1 ≥ 0`, `a
i ∈ (0, 1)`, and `x` satisfying `0 ≤ (x i).1` and `0 ≤ (x i).2` for every `i`, `ChopFeasible r a
r₀ x` implies `r₀ + ∑ i, (x i).2 ≤ 1` and `(x i).1 ≤ 1 + (x i).2 / (1 - a i)` for every `i`. -/
theorem chopFeasible_bound (h1 : ∀ i, 0 ≤ r i 1) {x : Fin n → ℝ × ℝ}
    (hadm : ∀ i, 0 ≤ (x i).1 ∧ 0 ≤ (x i).2) (hfeas : ChopFeasible r a r₀ x) :
    r₀ + ∑ i, (x i).2 ≤ 1 ∧ ∀ i, (x i).1 ≤ 1 + (x i).2 / (1 - a i) := by
  set μ := fun j => (chopLaws r a r₀ x j : Measure ℝ)
  constructor
  · -- the equal-revenue buyer: `b (1 - u) ≥ (1 - δ) b` on `(0, δ]`
    set b := r₀ + ∑ i, (x i).2
    by_contra hb
    push Not at hb
    -- choose `δ` with `(1 - δ) b > 1`
    set δ := (b - 1) / (2 * b)
    have hb0 : 0 < b := by linarith
    have hδ : δ ∈ Ioc (0 : ℝ) 1 := ⟨div_pos (by linarith) (by linarith), by
      rw [div_le_one (by linarith)]; linarith⟩
    have hσ := le_one_of_feasible μ hfeas 0 (s := fun q => b * (1 - q))
      (by fun_prop : Measurable fun q : ℝ => b * (1 - q)).aemeasurable rfl hδ
      (σ := (1 - δ) * b) fun u hu => by
        have := hu.2; nlinarith
    have : (1 - δ) * b = (b + 1) / 2 := by simp only [δ]; field_simp; ring
    linarith
  · intro i
    by_contra hci
    push Not at hci
    have h1a : 0 < 1 - a i := by linarith [(ha i).2]
    set c := (x i).1
    set d := (x i).2
    set e := c - d / (1 - a i)
    have he : 1 < e := by simp only [e]; linarith
    have hc0 : 0 < c := by
      have : 0 ≤ d / (1 - a i) := div_nonneg (hadm i).2 h1a.le
      linarith
    -- choose `δ ≤ a i` with `(1 - δ) c - d/(1 - a i) > 1`
    set δ := min (a i) ((e - 1) / (2 * c))
    have hδ0 : 0 < δ := lt_min (ha i).1 (div_pos (by linarith) (by linarith))
    have hδ : δ ∈ Ioc (0 : ℝ) 1 := ⟨hδ0, (min_le_left _ _).trans (ha i).2.le⟩
    have hδc : δ * c ≤ (e - 1) / 2 := by
      have := min_le_right (a i) ((e - 1) / (2 * c))
      rw [le_div_iff₀ (by linarith)] at this
      linarith
    have hσ := le_one_of_feasible μ hfeas i.succ (s := hullChop (r i) (a i) c d)
      (aemeasurable_of_continuousOn_Ioo (continuousOn_hullChop (hc i) (ha i) c d)) rfl hδ
      (σ := (1 - δ) * c - d / (1 - a i)) fun u hu => by
        have hge := hullChop_ge (c := c) (hc i) (h1 i) (ha i) (hadm i).2 hu.1.le
          (hu.2.trans (min_le_left _ _))
        have : (1 - δ) * c ≤ (1 - u) * c := by nlinarith [hu.2]
        linarith
    have : (1 - δ) * c - d / (1 - a i) = e - δ * c := by simp only [e]; ring
    linarith

/-- **Compactness of admissible feasible parameters.** For continuous `r i` on `[0, 1]` with `r
i 0 ≥ 0`, `r i 1 ≥ 0`, `a i ∈ (0, 1)`, and `r₀ ≥ 0`, `chopAdmissible r a r₀` is compact. -/
theorem isCompact_chopAdmissible (hr₀ : 0 ≤ r₀) (h1 : ∀ i, 0 ≤ r i 1) (h0 : ∀ i, 0 ≤ r i 0) :
    IsCompact (chopAdmissible r a r₀) := by
  -- a closed subset of a product of compact boxes
  set box : Set (Fin n → ℝ × ℝ) :=
    univ.pi fun i => Icc ((0 : ℝ), (0 : ℝ)) (1 + 1 / (1 - a i), (1 : ℝ))
  have hbox : IsCompact box := isCompact_univ_pi fun i => isCompact_Icc
  have hclosed : IsClosed (chopAdmissible r a r₀) := by
    have e : chopAdmissible r a r₀ =
        {x | ∀ i, r i 0 ≤ (x i).1 ∧ 0 ≤ (x i).2 ∧ (x i).2 ≤ (x i).1} ∩
          {x | ChopFeasible r a r₀ x} := rfl
    rw [e]
    refine IsClosed.inter ?_ (isClosed_chopFeasible r₀ hc ha)
    simp only [ofPred_forall]
    refine isClosed_iInter fun i => ?_
    have hci : Continuous fun x : Fin n → ℝ × ℝ => x i := continuous_apply i
    exact ((isClosed_le continuous_const hci.fst).inter
      ((isClosed_le continuous_const hci.snd).inter (isClosed_le hci.snd hci.fst)))
  refine hbox.of_isClosed_subset hclosed fun x hx => ?_
  obtain ⟨hadm, hfeas⟩ := hx
  have hb := chopFeasible_bound r₀ hc ha h1
    (fun i => ⟨(h0 i).trans (hadm i).1, (hadm i).2.1⟩) hfeas
  simp only [box, mem_univ_pi, mem_Icc]
  intro i
  have h1a : 0 < 1 - a i := by linarith [(ha i).2]
  have hd1 : (x i).2 ≤ 1 := by
    have : (x i).2 ≤ ∑ j, (x j).2 :=
      Finset.single_le_sum (f := fun j => (x j).2) (fun j _ => (hadm j).2.1) (Finset.mem_univ i)
    linarith [hb.1]
  have hc1 : (x i).1 ≤ 1 + 1 / (1 - a i) :=
    (hb.2 i).trans (by gcongr)
  exact ⟨⟨(h0 i).trans (hadm i).1, (hadm i).2.1⟩, hc1, hd1⟩

/-- Under the hypotheses of `isCompact_chopAdmissible`, if the admissible set is nonempty then
it contains a lexicographic maximizer of `(r₀ + ∑ cᵢ, r₀ + ∑ dᵢ)`. -/
theorem exists_lexMax_chop (hr₀ : 0 ≤ r₀) (h1 : ∀ i, 0 ≤ r i 1) (h0 : ∀ i, 0 ≤ r i 0)
    (hne : (chopAdmissible r a r₀).Nonempty) :
    ∃ x ∈ chopAdmissible r a r₀, ∀ y ∈ chopAdmissible r a r₀,
      r₀ + ∑ i, (y i).1 < r₀ + ∑ i, (x i).1 ∨
        (r₀ + ∑ i, (y i).1 = r₀ + ∑ i, (x i).1 ∧ r₀ + ∑ i, (y i).2 ≤ r₀ + ∑ i, (x i).2) :=
  exists_lexMax (isCompact_chopAdmissible r₀ hc ha hr₀ h1 h0) hne
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))

omit hc ha in
/-- If every `rᵢ(0) ≥ 0` and the base parameters satisfy `ChopFeasible r a r₀`, then `(cᵢ, dᵢ) =
(rᵢ(0), 0)` belongs to `chopAdmissible r a r₀`. -/
theorem base_mem_chopAdmissible (h0 : ∀ i, 0 ≤ r i 0)
    (hfeas : ChopFeasible r a r₀ fun i => (r i 0, 0)) :
    (fun i => (r i 0, (0 : ℝ))) ∈ chopAdmissible r a r₀ :=
  ⟨fun i => ⟨le_rfl, le_rfl, h0 i⟩, hfeas⟩

end Family

end MathlibExt.GameTheory.MechanismDesign.JQCompact
