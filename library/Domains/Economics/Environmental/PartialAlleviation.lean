/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

@[expose] public section

/-!
# Optimal partial alleviation of catastrophes: the Kuhn–Tucker conditions

In Martin and Pindyck's multiple-catastrophe model, alleviating catastrophe `j` by probability
`pⱼ ∈ [0, 1]` costs a permanent fraction `τⱼ(pⱼ)` of consumption. With `Bⱼ ≥ 0` the benefit of
eliminating `j`, `Kⱼ(p) = (1 − τⱼ(p))^(1−η) − 1` and `kⱼ = log(1 + Kⱼ)`, the planner maximizes
`F(p) = log(1 + ∑ⱼ pⱼ Bⱼ) − ∑ⱼ kⱼ(pⱼ)` over the box `[0, 1]^N`. This module proves:

* Part 1 (`benefit_eq`, `welfareAfter_eq`, `welfareAfter_le_iff`): taking the model's welfare
  formula after alleviation and the defining equation of the willingness to pay `wⱼ` as inputs,
  `Bⱼ = Aⱼ / D`, the welfare is `∏ⱼ (1 + Kⱼ(pⱼ)) / ((1 − η) D (1 + ∑ⱼ pⱼ Bⱼ))`, and for
  `η > 1` comparing welfare on the box is comparing `F`;
* Part 2 (`concaveOn_objective`, `isMax_iff_kuhnTucker`): if every `kⱼ` is convex on `[0, 1]`
  with a derivative within `[0, 1]` (one-sided at the endpoints), `F` is concave and `p*` in the
  box maximizes `F` exactly when the Kuhn–Tucker conditions hold; necessity
  (`coordCond_of_isMax`) needs no convexity.

The multiple-catastrophe model itself (the welfare formula and the equation defining `wⱼ`) is not
formalized here; Part 1 takes those as hypotheses and inputs.

## References

* I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of Scylla and
  Charybdis", American Economic Review 105 (2015), 2947–2985, Section IV.A.2 (Optimal Partial
  Alleviation); read in the authors' final accepted manuscript (LSE Research Online), PDF
  pp. 25–26 (printed pp. 23–24). The source's alternative Inada-type costs with infinite endpoint
  slopes are not covered: the derivatives here are finite and one-sided at the endpoints.
-/

open Real Set Filter
open scoped Topology

namespace Domains.Economics.Environmental.PartialAlleviation

variable {N : ℕ}

/-- The log objective `F(p) = log(1 + ∑ⱼ pⱼ Bⱼ) − ∑ⱼ kⱼ(pⱼ)`.

Source: I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of
Scylla and Charybdis", American Economic Review 105 (2015), 2947–2985, Section IV.A.2 (accepted
manuscript, PDF pp. 25–26) (the
logarithmic form of the partial-alleviation problem). -/
noncomputable def objective (B : Fin N → ℝ) (k : Fin N → ℝ → ℝ) (p : Fin N → ℝ) : ℝ :=
  log (1 + ∑ i, p i * B i) - ∑ i, k i (p i)

/-- The partial derivative `dⱼ(p) = Bⱼ / (1 + ∑ᵢ pᵢ Bᵢ) − kⱼ'(pⱼ)` of the objective in `pⱼ`.

Source: I. W. R. Martin and R. S. Pindyck, American Economic Review 105 (2015), Section IV.A.2
(the first-order conditions). -/
noncomputable def marginal (B : Fin N → ℝ) (k' : Fin N → ℝ → ℝ) (p : Fin N → ℝ) (j : Fin N) : ℝ :=
  B j / (1 + ∑ i, p i * B i) - k' j (p j)

/-- The box `[0, 1]^N` of alleviation levels.

Source: I. W. R. Martin and R. S. Pindyck, American Economic Review 105 (2015), Section IV.A.2. -/
def Box (p : Fin N → ℝ) : Prop := ∀ i, p i ∈ Icc (0 : ℝ) 1

/-- The Kuhn–Tucker conditions: multipliers `γⱼ, μⱼ ≥ 0` with `dⱼ = γⱼ − μⱼ`, `γⱼ (pⱼ − 1) = 0`
and `μⱼ pⱼ = 0`.

Source: I. W. R. Martin and R. S. Pindyck, American Economic Review 105 (2015), Section IV.A.2
(the Kuhn–Tucker conditions with multipliers `γⱼ` and `μⱼ`). -/
def KuhnTucker (B : Fin N → ℝ) (k' : Fin N → ℝ → ℝ) (p : Fin N → ℝ) : Prop :=
  ∀ j, ∃ γ μ : ℝ, 0 ≤ γ ∧ 0 ≤ μ ∧ marginal B k' p j = γ - μ ∧ γ * (p j - 1) = 0 ∧ μ * p j = 0

/-- The coordinate condition: `dⱼ ≤ 0` where `pⱼ < 1` and `dⱼ ≥ 0` where `pⱼ > 0`.

Derived here. -/
def CoordCond (B : Fin N → ℝ) (k' : Fin N → ℝ → ℝ) (p : Fin N → ℝ) : Prop :=
  ∀ j, (p j < 1 → marginal B k' p j ≤ 0) ∧ (0 < p j → 0 ≤ marginal B k' p j)

/-- **Multipliers and the coordinate condition.** On the box, the Kuhn–Tucker conditions hold
exactly when the coordinate condition does.

Derived here. -/
theorem kuhnTucker_iff_coordCond {B : Fin N → ℝ} {k' : Fin N → ℝ → ℝ} {p : Fin N → ℝ}
    (hp : Box p) : KuhnTucker B k' p ↔ CoordCond B k' p := by
  constructor
  · intro h j
    obtain ⟨γ, μ, hγ, hμ, hd, h1, h0⟩ := h j
    constructor
    · intro hlt
      have : γ = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · exact h
        · exact absurd h (by linarith)
      rw [hd, this]; linarith
    · intro hpos
      have : μ = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact h
        · exact absurd h hpos.ne'
      rw [hd, this]; linarith
  · intro h j
    set d := marginal B k' p j
    refine ⟨max d 0, max (-d) 0, le_max_right _ _, le_max_right _ _, ?_, ?_, ?_⟩
    · rcases le_total d 0 with hd | hd
      · rw [max_eq_right hd, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hd, max_eq_right (by linarith)]; ring
    · rcases le_or_gt d 0 with hd | hd
      · rw [max_eq_right hd, zero_mul]
      · have : ¬ p j < 1 := fun hlt => absurd ((h j).1 hlt) (not_le.mpr hd)
        have : p j = 1 := le_antisymm (hp j).2 (not_lt.mp this)
        rw [this, sub_self, mul_zero]
    · rcases le_or_gt 0 d with hd | hd
      · rw [max_eq_right (by linarith : -d ≤ 0), zero_mul]
      · have : ¬ 0 < p j := fun hpos => absurd ((h j).2 hpos) (not_le.mpr hd)
        have : p j = 0 := le_antisymm (not_lt.mp this) (hp j).1
        rw [this, mul_zero]

/-- The tangent-line bound for the logarithm: `log(1 + s) ≤ log(1 + t) + (s − t)/(1 + t)` for
`s, t ≥ 0`.

Derived here. -/
theorem log_one_add_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    log (1 + s) ≤ log (1 + t) + (s - t) / (1 + t) := by
  have h1 : 0 < 1 + s := by linarith
  have h2 : 0 < 1 + t := by linarith
  have := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne'] at this
  have e : (1 + s) / (1 + t) - 1 = (s - t) / (1 + t) := by field_simp; ring
  linarith

/-- The supporting-line bound for a convex function on `[0, 1]` with a derivative within `[0, 1]`
(one-sided at the endpoints).

Derived here, from `ConvexOn.le_slope_of_hasDerivWithinAt` and
`ConvexOn.slope_le_of_hasDerivWithinAt`. -/
theorem supporting_line {f : ℝ → ℝ} {f' x y : ℝ} (hf : ConvexOn ℝ (Icc 0 1) f)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hd : HasDerivWithinAt f f' (Icc 0 1) x) :
    f x + f' * (y - x) ≤ f y := by
  rcases lt_trichotomy x y with h | h | h
  · have := hf.le_slope_of_hasDerivWithinAt hx hy h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · subst h; simp
  · have := hf.slope_le_of_hasDerivWithinAt hy hx h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith

theorem sum_nonneg_of_box {B : Fin N → ℝ} (hB : ∀ i, 0 ≤ B i) {p : Fin N → ℝ} (hp : Box p) :
    0 ≤ ∑ i, p i * B i :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i).1 (hB i)

/-- **Sufficiency of the coordinate condition.** With `Bⱼ ≥ 0` and each `kⱼ` convex on `[0, 1]`
with derivative `kⱼ'` within `[0, 1]`, a point of the box satisfying the coordinate condition
maximizes the objective over the box.

Derived here: the objective lies below its first-order expansion at `p*`, whose linear part is
nonpositive on the box.

Source: I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of
Scylla and Charybdis", American Economic Review 105 (2015), 2947–2985, Section IV.A.2 (accepted
manuscript, PDF pp. 25–26) (the
Kuhn–Tucker conditions for the partial-alleviation problem). -/
theorem le_objective_of_coordCond {B : Fin N → ℝ} {k k' : Fin N → ℝ → ℝ} (hB : ∀ i, 0 ≤ B i)
    (hk : ∀ i, ConvexOn ℝ (Icc 0 1) (k i))
    (hd : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (k i) (k' i s) (Icc 0 1) s)
    {q : Fin N → ℝ} (hq : Box q) (hc : CoordCond B k' q) {p : Fin N → ℝ} (hp : Box p) :
    objective B k p ≤ objective B k q := by
  set Sq := ∑ i, q i * B i with hSqdef
  set Sp := ∑ i, p i * B i with hSpdef
  have hSq : 0 ≤ Sq := sum_nonneg_of_box hB hq
  have hSp : 0 ≤ Sp := sum_nonneg_of_box hB hp
  have hlog := log_one_add_le hSp hSq
  have hkk : ∀ i, k i (q i) + k' i (q i) * (p i - q i) ≤ k i (p i) := fun i =>
    supporting_line (hk i) (hq i) (hp i) (hd i (q i) (hq i))
  have hlin : ∀ i, marginal B k' q i * (p i - q i) ≤ 0 := by
    intro i
    rcases lt_trichotomy (p i) (q i) with h | h | h
    · have := (hc i).2 (lt_of_le_of_lt (hp i).1 h)
      exact mul_nonpos_of_nonneg_of_nonpos this (by linarith)
    · rw [h, sub_self, mul_zero]
    · have := (hc i).1 (lt_of_lt_of_le h (hp i).2)
      exact mul_nonpos_of_nonpos_of_nonneg this (by linarith)
  have hsum : ∑ i, marginal B k' q i * (p i - q i) =
      (Sp - Sq) / (1 + Sq) - ∑ i, k' i (q i) * (p i - q i) := by
    simp only [marginal, sub_mul, Finset.sum_sub_distrib]
    congr 1
    have e : Sp - Sq = ∑ i, (p i - q i) * B i := by
      simp only [hSpdef, hSqdef, ← Finset.sum_sub_distrib, sub_mul]
    rw [e, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hle : ∑ i, marginal B k' q i * (p i - q i) ≤ 0 :=
    Finset.sum_nonpos fun i _ => hlin i
  have hk_sum : ∑ i, k i (q i) + ∑ i, k' i (q i) * (p i - q i) ≤ ∑ i, k i (p i) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ => hkk i
  unfold objective
  linarith

/-- Changing one coordinate in a weighted sum.

Derived here. -/
theorem sum_update_mul (B q : Fin N → ℝ) (j : Fin N) (s : ℝ) :
    ∑ i, Function.update q j s i * B i = s * B j + ∑ i ∈ Finset.univ.erase j, q i * B i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Changing one coordinate in a sum of coordinate functions.

Derived here. -/
theorem sum_update_apply (k : Fin N → ℝ → ℝ) (q : Fin N → ℝ) (j : Fin N) (s : ℝ) :
    ∑ i, k i (Function.update q j s i) = k j s + ∑ i ∈ Finset.univ.erase j, k i (q i) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- The objective restricted to coordinate `j` has derivative `dⱼ` within `[0, 1]` at `qⱼ`.

Derived here. -/
theorem hasDerivWithinAt_objective_update {B : Fin N → ℝ} {k k' : Fin N → ℝ → ℝ}
    (hB : ∀ i, 0 ≤ B i)
    (hd : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (k i) (k' i s) (Icc 0 1) s)
    {q : Fin N → ℝ} (hq : Box q) (j : Fin N) :
    HasDerivWithinAt (fun s => objective B k (Function.update q j s)) (marginal B k' q j)
      (Icc 0 1) (q j) := by
  set C := ∑ i ∈ Finset.univ.erase j, q i * B i
  set C' := ∑ i ∈ Finset.univ.erase j, k i (q i)
  have hS : ∑ i, q i * B i = q j * B j + C := by
    have := sum_update_mul B q j (q j); rwa [Function.update_eq_self] at this
  have hpos : 0 < 1 + (q j * B j + C) := by
    rw [← hS]; linarith [sum_nonneg_of_box hB hq]
  have hfun : (fun s => objective B k (Function.update q j s)) =
      fun s => log (1 + (s * B j + C)) - (k j s + C') := by
    funext s; unfold objective; rw [sum_update_mul, sum_update_apply]
  rw [hfun]
  have hlin : HasDerivAt (fun s => 1 + (s * B j + C)) (B j) (q j) := by
    simpa using (((hasDerivAt_id (q j)).mul_const (B j)).add_const C).const_add 1
  have hlog := (hlin.log hpos.ne').hasDerivWithinAt (s := Icc 0 1)
  have hkj := (hd j (q j) (hq j)).add_const C'
  convert hlog.sub hkj using 1
  unfold marginal
  rw [hS]

/-- **Necessity of the coordinate condition.** With `Bⱼ ≥ 0` and each `kⱼ` differentiable within
`[0, 1]`, a maximizer of the objective over the box satisfies the coordinate condition. No
convexity is needed.

Derived here, from the one-sided difference quotients in each coordinate.

Source: I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of
Scylla and Charybdis", American Economic Review 105 (2015), 2947–2985, Section IV.A.2 (accepted
manuscript, PDF pp. 25–26) (the
Kuhn–Tucker conditions for the partial-alleviation problem). -/
theorem coordCond_of_isMax {B : Fin N → ℝ} {k k' : Fin N → ℝ → ℝ} (hB : ∀ i, 0 ≤ B i)
    (hd : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (k i) (k' i s) (Icc 0 1) s)
    {q : Fin N → ℝ} (hq : Box q) (hmax : ∀ p, Box p → objective B k p ≤ objective B k q) :
    CoordCond B k' q := by
  intro j
  set φ : ℝ → ℝ := fun s => objective B k (Function.update q j s) with hφ
  have hφd : HasDerivWithinAt φ (marginal B k' q j) (Icc 0 1) (q j) :=
    hasDerivWithinAt_objective_update hB hd hq j
  have hφq : φ (q j) = objective B k q := by simp [hφ]
  have hφle : ∀ s ∈ Icc (0 : ℝ) 1, φ s ≤ φ (q j) := by
    intro s hs
    rw [hφq]
    refine hmax _ fun i => ?_
    by_cases hij : i = j
    · subst hij; simpa using hs
    · rw [Function.update_of_ne hij]; exact hq i
  constructor
  · intro hlt
    have hI : HasDerivWithinAt φ (marginal B k' q j) (Ioi (q j)) (q j) :=
      hφd.mono_of_mem_nhdsWithin (mem_of_superset (Ico_mem_nhdsGT hlt)
        fun s hs => ⟨(hq j).1.trans hs.1, hs.2.le⟩)
    have ht := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (q j))).mp hI
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith [hφle s ⟨(hq j).1.trans hs.1.le, hs.2.le⟩]) (by linarith [hs.1])
  · intro hpos
    have hI : HasDerivWithinAt φ (marginal B k' q j) (Iio (q j)) (q j) :=
      hφd.mono_of_mem_nhdsWithin (mem_of_superset (Ioc_mem_nhdsLT hpos)
        fun s hs => ⟨hs.1.le, hs.2.trans (hq j).2⟩)
    have ht := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (q j))).mp hI
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
    rw [slope_def_field]
    exact div_nonneg_of_nonpos
      (by linarith [hφle s ⟨hs.1.le, hs.2.le.trans (hq j).2⟩]) (by linarith [hs.2])

/-- **The Kuhn–Tucker characterization.** With `Bⱼ ≥ 0` and each `kⱼ` convex on `[0, 1]` with
derivative `kⱼ'` within `[0, 1]` (one-sided at the endpoints), a point of the box maximizes the
objective over the box if and only if the Kuhn–Tucker conditions hold there.

Derived here, from `coordCond_of_isMax`, `le_objective_of_coordCond` and
`kuhnTucker_iff_coordCond`.

Source: I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of
Scylla and Charybdis", American Economic Review 105 (2015), 2947–2985, Section IV.A.2 (accepted
manuscript, PDF pp. 25–26) (the
Kuhn–Tucker conditions for the partial-alleviation problem). -/
theorem isMax_iff_kuhnTucker {B : Fin N → ℝ} {k k' : Fin N → ℝ → ℝ} (hB : ∀ i, 0 ≤ B i)
    (hk : ∀ i, ConvexOn ℝ (Icc 0 1) (k i))
    (hd : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (k i) (k' i s) (Icc 0 1) s)
    {q : Fin N → ℝ} (hq : Box q) :
    (∀ p, Box p → objective B k p ≤ objective B k q) ↔ KuhnTucker B k' q := by
  rw [kuhnTucker_iff_coordCond hq]
  exact ⟨coordCond_of_isMax hB hd hq, fun hc p hp => le_objective_of_coordCond hB hk hd hq hc hp⟩

/-- The box is convex.

Derived here. -/
theorem convex_box : Convex ℝ {p : Fin N → ℝ | Box p} :=
  fun _ hx _ hy _ _ ha hb hab i => by
    simpa using (convex_Icc (0 : ℝ) 1) (hx i) (hy i) ha hb hab

/-- **The objective is concave.** With `Bⱼ ≥ 0` and each `kⱼ` convex on `[0, 1]`, the objective
is concave on the box.

Derived here: `log` is concave and `p ↦ 1 + ∑ⱼ pⱼ Bⱼ` is affine and positive on the box.

Source: I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of
Scylla and Charybdis", American Economic Review 105 (2015), 2947–2985, Section IV.A.2 (accepted
manuscript, PDF pp. 25–26) (the convexity assumption). -/
theorem concaveOn_objective {B : Fin N → ℝ} {k : Fin N → ℝ → ℝ} (hB : ∀ i, 0 ≤ B i)
    (hk : ∀ i, ConvexOn ℝ (Icc 0 1) (k i)) :
    ConcaveOn ℝ {p : Fin N → ℝ | Box p} (objective B k) := by
  refine ⟨convex_box, fun x hx y hy a b ha hb hab => ?_⟩
  have hSx := sum_nonneg_of_box hB hx
  have hSy := sum_nonneg_of_box hB hy
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 (show (0 : ℝ) < 1 + ∑ i, x i * B i by linarith)
    (show (0 : ℝ) < 1 + ∑ i, y i * B i by linarith) ha hb hab
  have hlin : ∑ i, (a • x + b • y) i * B i = a * ∑ i, x i * B i + b * ∑ i, y i * B i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hk_sum : ∑ i, k i ((a • x + b • y) i) ≤ a * ∑ i, k i (x i) + b * ∑ i, k i (y i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa [smul_eq_mul] using (hk i).2 (hx i) (hy i) ha hb hab
  have harg : a * (1 + ∑ i, x i * B i) + b * (1 + ∑ i, y i * B i) =
      1 + ∑ i, (a • x + b • y) i * B i := by
    rw [hlin]; linear_combination hab
  simp only [smul_eq_mul] at hlog
  rw [harg] at hlog
  unfold objective
  simp only [smul_eq_mul]
  nlinarith [hlog, hk_sum]

section Welfare

/-- The cost factor `Kⱼ(p) = (1 − τⱼ(p))^(1−η) − 1` of alleviating catastrophe `j` by `p`.

Source: I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of
Scylla and Charybdis", American Economic Review 105 (2015), 2947–2985, Section IV.A.2 (accepted
manuscript, PDF pp. 25–26) (the cost functions `τⱼ` and `Kⱼ`). -/
noncomputable def costFactor (η : ℝ) (τ : Fin N → ℝ → ℝ) (j : Fin N) (s : ℝ) : ℝ :=
  (1 - τ j s) ^ (1 - η) - 1

/-- The log cost `kⱼ(p) = log(1 + Kⱼ(p))`.

Source: I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of
Scylla and Charybdis", American Economic Review 105 (2015), 2947–2985, Section IV.A.2 (accepted
manuscript, PDF pp. 25–26) (the log cost `kⱼ`). -/
noncomputable def logCost (η : ℝ) (τ : Fin N → ℝ → ℝ) (j : Fin N) (s : ℝ) : ℝ :=
  log (1 + costFactor η τ j s)

/-- The welfare after alleviating each `j` by `pⱼ` and paying the costs, in the form the model's
welfare formula gives: `∏ⱼ (1 − τⱼ(pⱼ))^(1−η) / ((1 − η)(D + ∑ⱼ pⱼ Aⱼ))`, where
`D = δ − κ(1 − η)` and `Aⱼ = λⱼ (Mⱼ − 1)` is the type-`j` term of `κ(1 − η)`. This formula comes
from the multiple-catastrophe model and is taken as given here.

Source: I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of
Scylla and Charybdis", American Economic Review 105 (2015), 2947–2985, Section IV.A.2 (accepted
manuscript, PDF pp. 25–26) (the partial-alleviation welfare). -/
noncomputable def welfareAfter (η D : ℝ) (A : Fin N → ℝ) (τ : Fin N → ℝ → ℝ)
    (p : Fin N → ℝ) : ℝ :=
  (∏ j, (1 - τ j (p j)) ^ (1 - η)) / ((1 - η) * (D + ∑ j, p j * A j))

/-- **The benefit is `Bⱼ = Aⱼ / D`.** If the willingness to pay `wⱼ` to eliminate type `j`
satisfies `(1 − wⱼ)^(1−η) = (D + Aⱼ) / D`, then `Bⱼ = (1 − wⱼ)^(1−η) − 1 = Aⱼ / D`.

Derived here.

Source: I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of
Scylla and Charybdis", American Economic Review 105 (2015), 2947–2985, Section IV.A.2 (accepted
manuscript, PDF pp. 25–26) (the benefit `Bⱼ`). -/
theorem benefit_eq {η D A w : ℝ} (hD : 0 < D) (hw : (1 - w) ^ (1 - η) = (D + A) / D) :
    (1 - w) ^ (1 - η) - 1 = A / D := by
  rw [hw]; field_simp; ring

/-- **The welfare after partial alleviation (Part 1).** With `D > 0` and
`(1 − wⱼ)^(1−η) = (D + Aⱼ)/D`, the welfare after alleviating by `p` and paying the costs is
`∏ⱼ (1 + Kⱼ(pⱼ)) / ((1 − η) D (1 + ∑ⱼ pⱼ Bⱼ))` with `Bⱼ = (1 − wⱼ)^(1−η) − 1`.

Derived here.

Source: I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of
Scylla and Charybdis", American Economic Review 105 (2015), 2947–2985, Section IV.A.2 (accepted
manuscript, PDF pp. 25–26) (the welfare in terms of `Bⱼ` and `Kⱼ`). -/
theorem welfareAfter_eq {η D : ℝ} {A w : Fin N → ℝ} (τ : Fin N → ℝ → ℝ) (hD : 0 < D)
    (hw : ∀ j, (1 - w j) ^ (1 - η) = (D + A j) / D) (p : Fin N → ℝ) :
    welfareAfter η D A τ p = (∏ j, (1 + costFactor η τ j (p j))) /
      ((1 - η) * D * (1 + ∑ j, p j * ((1 - w j) ^ (1 - η) - 1))) := by
  unfold welfareAfter costFactor
  simp only [add_sub_cancel]
  congr 1
  simp only [fun j => benefit_eq hD (hw j)]
  rw [mul_assoc]
  congr 1
  rw [mul_add, mul_one, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by field_simp

/-- **Maximizing welfare is maximizing the log objective (Part 1).** With `η > 1`, `D > 0`,
`Aⱼ ≥ 0`, `(1 − wⱼ)^(1−η) = (D + Aⱼ)/D` and costs `τⱼ(s) ∈ [0, 1)` on `[0, 1]`, for `p, q` in
the box the welfare after alleviation at `p` is at most that at `q` exactly when
`F(p) ≤ F(q)`, with `F` the objective for `Bⱼ = (1 − wⱼ)^(1−η) − 1` and `kⱼ = log(1 + Kⱼ)`.

Derived here: welfare is `−e^{−F}/((η − 1) D)`.

Source: I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of
Scylla and Charybdis", American Economic Review 105 (2015), 2947–2985, Section IV.A.2 (accepted
manuscript, PDF pp. 25–26) (the logarithmic form of the problem). -/
theorem welfareAfter_le_iff {η D : ℝ} {A w : Fin N → ℝ} {τ : Fin N → ℝ → ℝ} (hη : 1 < η)
    (hD : 0 < D) (hA : ∀ j, 0 ≤ A j) (hw : ∀ j, (1 - w j) ^ (1 - η) = (D + A j) / D)
    (hτ : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, τ j s ∈ Ico (0 : ℝ) 1) {p q : Fin N → ℝ} (hp : Box p)
    (hq : Box q) :
    welfareAfter η D A τ p ≤ welfareAfter η D A τ q ↔
      objective (fun j => (1 - w j) ^ (1 - η) - 1) (logCost η τ) p ≤
        objective (fun j => (1 - w j) ^ (1 - η) - 1) (logCost η τ) q := by
  set B : Fin N → ℝ := fun j => (1 - w j) ^ (1 - η) - 1 with hBdef
  have hB : ∀ j, 0 ≤ B j := fun j => by
    simp only [hBdef, benefit_eq hD (hw j)]; exact div_nonneg (hA j) hD.le
  have hc : 0 < (η - 1) * D := mul_pos (by linarith) hD
  have key : ∀ r, Box r → welfareAfter η D A τ r =
      -exp (-objective B (logCost η τ) r) / ((η - 1) * D) := by
    intro r hr
    rw [welfareAfter_eq τ hD hw r]
    have hS : 0 < 1 + ∑ j, r j * B j := by linarith [sum_nonneg_of_box hB hr]
    have hK : ∀ j, 0 < 1 + costFactor η τ j (r j) := fun j => by
      unfold costFactor
      have := hτ j (r j) (hr j)
      simpa using Real.rpow_pos_of_pos (by linarith [this.2] : (0 : ℝ) < 1 - τ j (r j)) (1 - η)
    have hobj : exp (-objective B (logCost η τ) r) =
        (∏ j, (1 + costFactor η τ j (r j))) / (1 + ∑ j, r j * B j) := by
      unfold objective logCost
      rw [neg_sub, Real.exp_sub, Real.exp_sum, Real.exp_log hS]
      simp only [fun j => Real.exp_log (hK j)]
    rw [hobj]
    have hSeq : ∑ j, r j * ((1 - w j) ^ (1 - η) - 1) = ∑ j, r j * B j := rfl
    rw [hSeq]
    generalize ∏ j, (1 + costFactor η τ j (r j)) = P
    generalize ∑ j, r j * B j = S at hS ⊢
    have hD0 : D ≠ 0 := hD.ne'
    have hS0 : 1 + S ≠ 0 := hS.ne'
    have hη0 : η - 1 ≠ 0 := by linarith
    have hη1 : 1 - η ≠ 0 := by linarith
    field_simp
    ring
  rw [key p hp, key q hq, div_le_div_iff_of_pos_right hc, neg_le_neg_iff, Real.exp_le_exp,
    neg_le_neg_iff]

end Welfare

end Domains.Economics.Environmental.PartialAlleviation
