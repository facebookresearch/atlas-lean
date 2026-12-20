/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveIid
public import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! # Sharpness of `π²/6` on regular (triangular) instances

A variant of Example 3 and Lemma 8 of Jin, Lu, Tang and Xiao. Fix `1 < a < b`. A grid
`a = w₀ < w₁ < ⋯ < w_{n+1} = b` of mesh `δ = (b - a)/(n + 1)` carries, at each grid point `j`,
`n + 1` independent triangular bidders with top `wⱼ` and scale `rⱼ = ρⱼ / (n + 1)`; in the
paper's notation `TRI(v, q)` their atom mass is `q = rⱼ / (wⱼ + rⱼ)`. Here
`ρⱼ = V(wⱼ) - V(wⱼ₊₁)` for `j ≤ n` and `ρ_{n+1} = V(b)`, with `V(p) = -p log (1 - 1/p)`
(`vBudget`). For a price `p ≤ b`, the scales `ρⱼ` of the grid points `wⱼ ≥ p` sum to `V` at the
first such grid point (`sum_ge`); for `p > b` no grid point is selected and the sum is `0`.

The source's grid is different: Example 3 takes `a = 1 + ε`, `b = 1 + 1/ε`, `n` cells, `n`
bidders at `b` and one bidder at each other grid point. Here every grid point carries `n + 1`
copies, so each scale is small, and the endpoints are free. The bidders are indexed by
`Fin (gridIndexBound n + 1)` through the equivalence `gridIndexEquiv`.

* `ReserveGrid.anonymousPricingBenchmark_lawFin_le_one`, `..._pos`: `0 < AP ≤ 1` for every
  grid instance;
* `ReserveGrid.le_liminf_anonymousReserveBenchmark`: `liminf AR ≥ π²/6 - (a - 1) - 1/b` as the
  number of cells grows. The source's Lemma 8, for its own grid with `a = 1 + ε` and
  `b = 1 + 1/ε`, proves that reserve `a` earns at least `π²/6 - 3ε` for all large `n`;
* `sSup_regularRatios`: over nonempty finite markets of independent nonnegative values, each
  regular in the raw sense `IsRegular`, with `0 < AP < ∞`, the supremum of `AR/AP` is `π²/6`.

The lower bound uses nonidentical triangular laws. The two-bidder i.i.d. example from
`AnonymousReserveIid` uses a law that fails raw regularity (`not_isRegular_witnessLaw_one`).
No sharpness result for i.i.d. regular values or finite attainment is asserted.

Reference: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple
mechanisms", *SIAM Journal on Computing*, doi:10.1137/19M126178X; §4.3 of the author version
arXiv:1804.00480v2 (2020).
-/

open MeasureTheory Finset Real Filter Topology
open scoped ENNReal NNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! ### The function `V(p) = -p log (1 - 1/p)` -/

/-- Jin, Lu, Tang and Xiao use `V(p) = -p log (1 - 1/p)` at prices `p > 1`. In the grid
constructed here it bounds the total scale at grid points at or above `p` (`Vg_ceil_le`), not
the total scale of an arbitrary market. The definition extends to all real inputs by `1/0 = 0`,
`log 0 = 0` and `log t = ln |t|` for `t ≠ 0`. -/
noncomputable def vBudget (p : ℝ) : ℝ := -p * Real.log (1 - p⁻¹)

lemma hasSum_vBudget {p : ℝ} (hp : 1 < p) :
    HasSum (fun n : ℕ => (p⁻¹) ^ n / ((n : ℝ) + 1)) (vBudget p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hx : |p⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.2 hp0)]; exact inv_lt_one_of_one_lt₀ hp
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one hx).mul_left p
  convert h using 1
  · funext n
    rw [pow_succ]
    field_simp
  · simp [vBudget]

lemma vBudget_le_of_le {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) : vBudget q ≤ vBudget p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine hasSum_le (fun n => ?_) (hasSum_vBudget (hp.trans_le hpq)) (hasSum_vBudget hp)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.2 (hp0.trans_le hpq).le)
    (inv_anti₀ hp0 hpq) n) (by positivity)

lemma vBudget_lt_of_lt {p q : ℝ} (hp : 1 < p) (hpq : p < q) : vBudget q < vBudget p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine hasSum_lt (i := 1) (fun n => ?_) ?_ (hasSum_vBudget (hp.trans hpq)) (hasSum_vBudget hp)
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.2 (hp0.trans hpq).le)
      (inv_anti₀ hp0 hpq.le) n) (by positivity)
  · simp only [pow_one, Nat.cast_one]
    exact div_lt_div_of_pos_right (inv_strictAnti₀ hp0 hpq) (by norm_num)

lemma one_le_vBudget {p : ℝ} (hp : 1 < p) : 1 ≤ vBudget p := by
  have := le_hasSum (hasSum_vBudget hp) 0 fun j _ => by positivity
  simpa using this

lemma continuousAt_vBudget {p : ℝ} (hp : 1 < p) : ContinuousAt vBudget p := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have h1 : 1 - p⁻¹ ≠ 0 := (sub_pos.2 (inv_lt_one_of_one_lt₀ hp)).ne'
  exact (continuousAt_id.neg).mul ((continuousAt_const.sub (continuousAt_inv₀ hp0)).log h1)

lemma exp_neg_vBudget_div {p : ℝ} (hp : 1 < p) : Real.exp (-(vBudget p / p)) = 1 - p⁻¹ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have : -(vBudget p / p) = Real.log (1 - p⁻¹) := by
    rw [vBudget]; field_simp
  rw [this, Real.exp_log (sub_pos.2 (inv_lt_one_of_one_lt₀ hp))]

/-- Telescoping over an up-set of indices: for `k ≤ m`,
`∑ j ∈ range m, (if k ≤ j then f j - f (j + 1) else 0) = f k - f m`. -/
lemma sum_range_ite_sub (f : ℕ → ℝ) {k m : ℕ} (hkm : k ≤ m) :
    ∑ j ∈ range m, (if k ≤ j then f j - f (j + 1) else 0) = f k - f m := by
  induction m, hkm using Nat.le_induction with
  | base =>
    rw [sub_self]
    exact Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega)
  | succ m hkm ih =>
    rw [Finset.sum_range_succ, ih, ite_eq_left hkm]; ring

/-- ReserveGrid parameters `1 < a < b`. -/
structure ReserveGrid where
  /-- Lower grid endpoint, strictly greater than one. -/
  a : ℝ
  /-- Upper grid endpoint. -/
  b : ℝ
  one_lt_a : 1 < a
  a_lt_b : a < b

namespace ReserveGrid

variable (g : ReserveGrid) (n : ℕ)

/-- The mesh `δ = (b - a) / (n + 1)` of the grid with `n + 1` cells. -/
noncomputable def δ : ℝ := (g.b - g.a) / ((n : ℝ) + 1)

lemma δ_pos : 0 < g.δ n := div_pos (sub_pos.2 g.a_lt_b) (by positivity)

/-- Grid point `pt j = a + j δ`; `pt 0 = a` and `pt (n + 1) = b`. -/
noncomputable def pt (j : ℕ) : ℝ := g.a + j * g.δ n

lemma a_le_pt (j : ℕ) : g.a ≤ g.pt n j := by
  have := (g.δ_pos n).le
  unfold pt; nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]

lemma one_lt_pt (j : ℕ) : 1 < g.pt n j := g.one_lt_a.trans_le (g.a_le_pt n j)

lemma pt_lt_pt {j k : ℕ} (h : j < k) : g.pt n j < g.pt n k := by
  unfold pt
  have := mul_lt_mul_of_pos_right (Nat.cast_lt.2 h : (j : ℝ) < k) (g.δ_pos n)
  linarith

/-- `Vg j = V(pt j)` for `j ≤ n + 1`, and `Vg j = 0` beyond the last grid point. -/
noncomputable def Vg (j : ℕ) : ℝ := if j ≤ n + 1 then vBudget (g.pt n j) else 0

/-- The scale budget `ρ j = Vg j - Vg (j + 1)` of grid point `j`; `ρ (n + 1) = V(b)`. -/
noncomputable def ρ (j : ℕ) : ℝ := g.Vg n j - g.Vg n (j + 1)

lemma Vg_nonneg (j : ℕ) : 0 ≤ g.Vg n j := by
  unfold Vg; split_ifs
  · exact zero_le_one.trans (one_le_vBudget (g.one_lt_pt n j))
  · exact le_rfl

lemma ρ_pos {j : ℕ} (hj : j ≤ n + 1) : 0 < g.ρ n j := by
  unfold ρ Vg
  rw [ite_eq_left hj]
  rcases hj.lt_or_eq with h | h
  · rw [ite_eq_left (by omega)]
    exact sub_pos.2 (vBudget_lt_of_lt (g.one_lt_pt n j) (g.pt_lt_pt n (by omega)))
  · rw [ite_eq_right (by omega)]
    linarith [one_le_vBudget (g.one_lt_pt n j)]

lemma sum_ρ_from (k : ℕ) :
    ∑ j ∈ range (n + 2), (if k ≤ j then g.ρ n j else 0) = g.Vg n k := by
  by_cases hk : k ≤ n + 2
  · have := sum_range_ite_sub (g.Vg n) hk
    simp only [ρ]
    rw [this]
    simp [Vg]
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega)]
    simp only [Vg]
    rw [ite_eq_right (by omega)]

lemma sum_ρ : ∑ j ∈ range (n + 2), g.ρ n j = vBudget g.a := by
  have := g.sum_ρ_from n 0
  simp only [zero_le, ite_true] at this
  rw [this, Vg, ite_eq_left (by omega)]
  simp [pt]

lemma ρ_le (j : ℕ) (hj : j < n + 2) : g.ρ n j ≤ vBudget g.a := by
  rw [← g.sum_ρ n]
  exact Finset.single_le_sum (f := g.ρ n) (fun i hi => (g.ρ_pos n (by simp at hi; omega)).le)
    (by simpa using hj)

lemma sum_ρ_sq_le : ∑ j ∈ range (n + 2), g.ρ n j ^ 2 ≤ vBudget g.a ^ 2 := by
  calc ∑ j ∈ range (n + 2), g.ρ n j ^ 2 ≤ ∑ j ∈ range (n + 2), g.ρ n j * vBudget g.a :=
        Finset.sum_le_sum fun j hj => by
          have h0 := (g.ρ_pos n (j := j) (by simp at hj; omega)).le
          have h1 := g.ρ_le n j (by simpa using hj)
          nlinarith
    _ = vBudget g.a ^ 2 := by rw [← Finset.sum_mul, g.sum_ρ n]; ring

lemma le_pt_iff (x : ℝ) (j : ℕ) : x ≤ g.pt n j ↔ ⌈(x - g.a) / g.δ n⌉₊ ≤ j := by
  rw [Nat.ceil_le, div_le_iff₀ (g.δ_pos n), pt]
  constructor <;> intro h <;> linarith

lemma lt_pt_iff {x : ℝ} (hx : g.a ≤ x) (j : ℕ) :
    x < g.pt n j ↔ ⌊(x - g.a) / g.δ n⌋₊ + 1 ≤ j := by
  rw [← Nat.lt_iff_add_one_le, Nat.floor_lt (div_nonneg (by linarith) (g.δ_pos n).le),
    div_lt_iff₀ (g.δ_pos n), pt]
  constructor <;> intro h <;> linarith

lemma sum_ge (x : ℝ) :
    ∑ j ∈ range (n + 2), (if x ≤ g.pt n j then g.ρ n j else 0) =
      g.Vg n ⌈(x - g.a) / g.δ n⌉₊ := by
  rw [← g.sum_ρ_from n]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [g.le_pt_iff n x j]

lemma sum_gt {x : ℝ} (hx : g.a ≤ x) :
    ∑ j ∈ range (n + 2), (if x < g.pt n j then g.ρ n j else 0) =
      g.Vg n (⌊(x - g.a) / g.δ n⌋₊ + 1) := by
  rw [← g.sum_ρ_from n]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [g.lt_pt_iff n hx j]

lemma Vg_ceil_le {x : ℝ} (hx : 1 < x) : g.Vg n ⌈(x - g.a) / g.δ n⌉₊ ≤ vBudget x := by
  unfold Vg
  split_ifs
  · exact vBudget_le_of_le hx ((g.le_pt_iff n x _).2 le_rfl)
  · exact zero_le_one.trans (one_le_vBudget hx)

lemma succ_mul_δ : ((n : ℝ) + 1) * g.δ n = g.b - g.a := by
  unfold δ; field_simp

/-- For `a ≤ x < b`, the index `⌊(x - a) / δ⌋₊ + 1` is at most `n + 1`, and its grid point lies
in `(x, x + δ]`. -/
lemma floor_succ_spec {x : ℝ} (hax : g.a ≤ x) (hxb : x < g.b) :
    ⌊(x - g.a) / g.δ n⌋₊ + 1 ≤ n + 1 ∧ x < g.pt n (⌊(x - g.a) / g.δ n⌋₊ + 1) ∧
      g.pt n (⌊(x - g.a) / g.δ n⌋₊ + 1) ≤ x + g.δ n := by
  have hδ := g.δ_pos n
  set t := (x - g.a) / g.δ n with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hδ.le
  have htn : t < ((n + 1 : ℕ) : ℝ) := by
    rw [ht, div_lt_iff₀ hδ]; push_cast; linarith [g.succ_mul_δ n]
  refine ⟨?_, (g.lt_pt_iff n hax _).2 le_rfl, ?_⟩
  · have := (Nat.floor_lt ht0).2 htn; omega
  · have hfl := Nat.floor_le ht0
    have htδ : t * g.δ n = x - g.a := by rw [ht]; field_simp
    unfold pt
    push_cast
    nlinarith

/-- Bidder parameters at grid point `j`: top value `wⱼ`, scale `ρⱼ/(n+1)`. -/
noncomputable def param (j : Fin (n + 2)) : TriParam :=
  ⟨g.pt n j, g.ρ n j / ((n : ℝ) + 1), zero_lt_one.trans (g.one_lt_pt n j),
    div_pos (g.ρ_pos n (by have := j.isLt; omega)) (by positivity)⟩

@[simp] lemma param_v (j : Fin (n + 2)) : (g.param n j).v = g.pt n j := rfl
@[simp] lemma param_r (j : Fin (n + 2)) : (g.param n j).r = g.ρ n j / ((n : ℝ) + 1) := rfl

/-- The grid instance: `n + 1` triangular bidders at each of the `n + 2` grid points. -/
noncomputable def law : Fin (n + 2) × Fin (n + 1) → Measure ℝ := fun ij => triLaw (g.param n ij.1)

instance (ij : Fin (n + 2) × Fin (n + 1)) : IsProbabilityMeasure (g.law n ij) := by
  unfold law; infer_instance

/-- `y x p (j, k) = ρ j / ((n + 1) x)` if `p j` holds and `0` otherwise: the scale divided by `x`
of each bidder at a grid point selected by `p`. -/
noncomputable def y (x : ℝ) (p : ℕ → Prop) [DecidablePred p] (ij : Fin (n + 2) × Fin (n + 1)) :
    ℝ := if p ij.1 then g.ρ n ij.1 / ((n : ℝ) + 1) / x else 0

lemma y_nonneg {x : ℝ} (hx : 0 < x) (p : ℕ → Prop) [DecidablePred p] (ij) :
    0 ≤ g.y n x p ij := by
  unfold y; split_ifs
  · exact div_nonneg (div_nonneg (g.ρ_pos n (by have := ij.1.isLt; omega)).le (by positivity))
      hx.le
  · exact le_rfl

lemma sum_y {x : ℝ} (p : ℕ → Prop) [DecidablePred p] :
    ∑ ij, g.y n x p ij = (∑ j ∈ range (n + 2), if p j then g.ρ n j else 0) / x := by
  rw [Fintype.sum_prod_type]
  simp only [y, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_div, ← Fin.sum_univ_eq_sum_range (fun j => (if p j then g.ρ n j else 0) / x)]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · push_cast; field_simp
  · simp

lemma sum_y_sq {x : ℝ} (hx : 0 < x) (p : ℕ → Prop) [DecidablePred p] :
    ∑ ij, g.y n x p ij ^ 2 ≤ vBudget g.a ^ 2 / (((n : ℝ) + 1) * x ^ 2) := by
  rw [Fintype.sum_prod_type]
  have hc : ∀ (j : Fin (n + 2)) (k : Fin (n + 1)), g.y n x p (j, k) = g.y n x p (j, 0) :=
    fun _ _ => rfl
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc ∑ j : Fin (n + 2), ((n + 1 : ℕ) : ℝ) * g.y n x p (j, 0) ^ 2
      ≤ ∑ j : Fin (n + 2), g.ρ n j ^ 2 / (((n : ℝ) + 1) * x ^ 2) :=
        Finset.sum_le_sum fun j _ => by
          unfold y
          split_ifs
          · push_cast; field_simp; exact le_rfl
          · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
            positivity
    _ = (∑ j ∈ range (n + 2), g.ρ n j ^ 2) / (((n : ℝ) + 1) * x ^ 2) := by
        rw [Finset.sum_div]
        exact Fin.sum_univ_eq_sum_range (fun j => g.ρ n j ^ 2 / (((n : ℝ) + 1) * x ^ 2)) _
    _ ≤ vBudget g.a ^ 2 / (((n : ℝ) + 1) * x ^ 2) :=
        div_le_div_of_nonneg_right (g.sum_ρ_sq_le n) (by positivity)

lemma law_Iic {x : ℝ} (hx : 0 < x) (ij : Fin (n + 2) × Fin (n + 1)) :
    (g.law n ij (Set.Iic x)).toReal = 1 / (1 + g.y n x (fun j => x < g.pt n j) ij) := by
  rw [law, triLaw_Iic_toReal _ hx]; rfl

lemma law_Iio {x : ℝ} (hx : 0 < x) (ij : Fin (n + 2) × Fin (n + 1)) :
    (g.law n ij (Set.Iio x)).toReal = 1 / (1 + g.y n x (fun j => x ≤ g.pt n j) ij) := by
  rw [law, triLaw_Iio_toReal _ hx]; rfl


/-- The number of bidders, minus one, in the grid instance with `n + 2` points and `n + 1`
bidders per point. -/
def gridIndexBound (n : ℕ) : ℕ := n * n + 3 * n + 1

lemma gridIndexBound_succ (n : ℕ) : gridIndexBound n + 1 = (n + 2) * (n + 1) := by
  unfold gridIndexBound; ring

/-- The equivalence between bidder indices and pairs (grid point, copy): bidder `i` sits at grid
point `(gridIndexEquiv n i).1` as copy `(gridIndexEquiv n i).2`. -/
def gridIndexEquiv (n : ℕ) : Fin (gridIndexBound n + 1) ≃ Fin (n + 2) × Fin (n + 1) :=
  (finCongr (gridIndexBound_succ n)).trans finProdFinEquiv.symm

/-- The grid instance indexed by `Fin (gridIndexBound n + 1)`:
`lawFin n i = law n (gridIndexEquiv n i)`. -/
noncomputable def lawFin (n : ℕ) : Fin (gridIndexBound n + 1) → Measure ℝ :=
  fun i => g.law n (gridIndexEquiv n i)

instance (i : Fin (gridIndexBound n + 1)) : IsProbabilityMeasure (g.lawFin n i) := by
  unfold lawFin; infer_instance

/-- The `y`-values of the reindexed instance: `yE n x p i = y n x p (gridIndexEquiv n i)`. -/
noncomputable def yE (x : ℝ) (p : ℕ → Prop) [DecidablePred p] (i : Fin (gridIndexBound n + 1)) :
    ℝ := g.y n x p (gridIndexEquiv n i)

lemma yE_nonneg {x : ℝ} (hx : 0 < x) (p : ℕ → Prop) [DecidablePred p] (i) :
    0 ≤ g.yE n x p i := g.y_nonneg n hx p _

lemma sum_yE {x : ℝ} (p : ℕ → Prop) [DecidablePred p] :
    ∑ i, g.yE n x p i = ∑ ij, g.y n x p ij :=
  (gridIndexEquiv n).sum_comp (g.y n x p)

lemma sum_yE_sq {x : ℝ} (p : ℕ → Prop) [DecidablePred p] :
    ∑ i, g.yE n x p i ^ 2 = ∑ ij, g.y n x p ij ^ 2 :=
  (gridIndexEquiv n).sum_comp (fun ij => g.y n x p ij ^ 2)

lemma lawFin_Iic {x : ℝ} (hx : 0 < x) (i : Fin (gridIndexBound n + 1)) :
    (g.lawFin n i (Set.Iic x)).toReal = 1 / (1 + g.yE n x (fun j => x < g.pt n j) i) :=
  g.law_Iic n hx _

lemma lawFin_Iio {x : ℝ} (hx : 0 < x) (i : Fin (gridIndexBound n + 1)) :
    (g.lawFin n i (Set.Iio x)).toReal = 1 / (1 + g.yE n x (fun j => x ≤ g.pt n j) i) :=
  g.law_Iio n hx _

/-- Feasibility: every grid instance has anonymous pricing benchmark at most `1`,
`anonymousPricingBenchmark (g.lawFin n) ≤ 1`. -/
theorem anonymousPricingBenchmark_lawFin_le_one : anonymousPricingBenchmark (g.lawFin n) ≤ 1 := by
  refine iSup₂_le fun p hp => ?_
  rw [ofReal_integral_anonymousReceipt _ hp]
  rcases le_or_gt p 1 with hp1 | hp1
  · exact (mul_le_of_le_one_right' prob_le_one).trans (ENNReal.ofReal_le_one.2 hp1)
  · have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
    have hprod : 1 - p⁻¹ ≤ ∏ i, (g.lawFin n i (Set.Iio p)).toReal := by
      simp_rw [g.lawFin_Iio n hp0]
      refine le_trans ?_ (exp_le_prod_one_div _ fun i => g.yE_nonneg n hp0 _ i)
      rw [g.sum_yE n, g.sum_y n, g.sum_ge n, ← exp_neg_vBudget_div hp1]
      exact Real.exp_le_exp.2
        (neg_le_neg (div_le_div_of_nonneg_right (g.Vg_ceil_le n hp1) hp0.le))
    rw [pi_le_highestBid _ hp0]
    have hQ : ∏ i, g.lawFin n i (Set.Iio p) ≤ 1 := Finset.prod_le_one fun i _ => prob_le_one
    rw [← ENNReal.ofReal_toReal (a := 1 - _) (ENNReal.sub_ne_top ENNReal.one_ne_top),
      ENNReal.toReal_sub_of_le hQ ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_prod,
      ← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have : p * (1 - ∏ i, (g.lawFin n i (Set.Iio p)).toReal) ≤ p * p⁻¹ :=
      mul_le_mul_of_nonneg_left (by linarith) hp0.le
    rwa [mul_inv_cancel₀ hp0.ne'] at this

/-- Every grid instance has strictly positive anonymous pricing benchmark,
`0 < anonymousPricingBenchmark (g.lawFin n)`. -/
theorem anonymousPricingBenchmark_lawFin_pos : 0 < anonymousPricingBenchmark (g.lawFin n) := by
  have ha0 : (0 : ℝ) < g.a := zero_lt_one.trans g.one_lt_a
  refine lt_of_lt_of_le ?_
    (ofReal_mul_measure_le_highestBid_le_anonymousPricingBenchmark _ ha0.le)
  rw [pi_le_highestBid _ ha0]
  refine ENNReal.mul_pos (by simpa using ha0) (tsub_pos_of_lt ?_).ne'
  set i0 : Fin (gridIndexBound n + 1) := (gridIndexEquiv n).symm (0, 0)
  rw [← Finset.mul_prod_erase univ _ (mem_univ i0)]
  have hy : 0 < g.yE n g.a (fun j => g.a ≤ g.pt n j) i0 := by
    simp only [yE, i0, Equiv.apply_symm_apply, y, Fin.val_zero, g.a_le_pt n 0, ite_true]
    exact div_pos (div_pos (g.ρ_pos n (by omega)) (by positivity)) ha0
  calc g.lawFin n i0 (Set.Iio g.a) * ∏ x ∈ univ.erase i0, g.lawFin n x (Set.Iio g.a)
      ≤ g.lawFin n i0 (Set.Iio g.a) * 1 :=
        mul_le_mul_right (Finset.prod_le_one fun i _ => prob_le_one) _
    _ < 1 := by
      rw [mul_one, ← ENNReal.ofReal_toReal (measure_ne_top _ _), g.lawFin_Iio n ha0]
      refine ENNReal.ofReal_lt_one.2 ?_
      rw [div_lt_one (by linarith)]
      linarith

lemma lawFin_isRegular (i : Fin (gridIndexBound n + 1)) : IsRegular (g.lawFin n i) :=
  isRegular_triLaw _

lemma lawFin_Iio_zero (i : Fin (gridIndexBound n + 1)) : g.lawFin n i (Set.Iio 0) = 0 :=
  triLaw_Iio_zero _

end ReserveGrid

lemma vBudget_div_eq {p : ℝ} (hp : 1 < p) : vBudget p / p = -Real.log (1 - p⁻¹) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  unfold vBudget; field_simp

/-- For `x > 1`, with `L = V(x) / x`, `1 - exp (-L) * (1 + L) = tailBound (1 / x)`. The
hypothesis is needed: at `x = 1/2` the extension has `log (-1) = 0`, so the left side is
`0`, while `tailBound 2 = 2`. -/
lemma one_sub_exp_mul_eq {x : ℝ} (hx : 1 < x) :
    1 - Real.exp (-(vBudget x / x)) * (1 + vBudget x / x) = tailBound (1 / x) := by
  rw [exp_neg_vBudget_div hx, vBudget_div_eq hx, tailBound, one_div]; ring


namespace ReserveGrid

variable (g : ReserveGrid)

lemma tendsto_δ : Tendsto g.δ atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have := h.const_mul (g.b - g.a)
  rw [mul_zero] at this
  refine this.congr fun n => ?_
  unfold δ; ring

/-- The index `above n x = ⌊(x - a) / δ⌋₊ + 1`. For `a ≤ x < b` it is the index of the first grid
point strictly above `x` (`floor_succ_spec`). Outside that range it need not be: below `a` the
first point above `x` has index `0`, and for `x ≥ b` the index exceeds `n + 1`. -/
noncomputable def above (n : ℕ) (x : ℝ) : ℕ := ⌊(x - g.a) / g.δ n⌋₊ + 1

/-- `Qb n x = V(a)² / ((n + 1) x²)`, the bound on the sum of the squared `y`-values used in
`tail_lower`. -/
noncomputable def Qb (n : ℕ) (x : ℝ) : ℝ := vBudget g.a ^ 2 / (((n : ℝ) + 1) * x ^ 2)

lemma tendsto_Qb (x : ℝ) : Tendsto (fun n => g.Qb n x) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have := h.const_mul (vBudget g.a ^ 2 / x ^ 2)
  rw [mul_zero] at this
  refine this.congr fun n => ?_
  unfold Qb; field_simp

lemma tail_lower (n : ℕ) {x : ℝ} (hax : g.a ≤ x) (hxb : x < g.b) :
    ENNReal.ofReal (1 - Real.exp (-(vBudget (g.pt n (g.above n x)) / x) + g.Qb n x) *
        (1 + vBudget (g.pt n (g.above n x)) / x)) ≤
      Measure.pi (g.lawFin n) {b | x < secondHighestBid b} := by
  have hx : 0 < x := lt_of_lt_of_le (zero_lt_one.trans g.one_lt_a) hax
  set p : ℕ → Prop := fun j => x < g.pt n j
  have hy := fun i => g.yE_nonneg n hx p i
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (pi_lt_secondHighestBid_ge (g.lawFin n) hx.le (g.yE n x p) hy
      fun i => g.lawFin_Iic n hx i)
  have hsum : ∑ i, g.yE n x p i = vBudget (g.pt n (g.above n x)) / x := by
    rw [g.sum_yE n p, g.sum_y n p, g.sum_gt n hax, Vg,
      ite_eq_left (g.floor_succ_spec n hax hxb).1]; rfl
  rw [hsum]
  have hS : 0 ≤ 1 + vBudget (g.pt n (g.above n x)) / x := by
    have := one_le_vBudget (g.one_lt_pt n (g.above n x)); positivity
  have hexp : Real.exp (-(vBudget (g.pt n (g.above n x)) / x) + ∑ i, g.yE n x p i ^ 2) ≤
      Real.exp (-(vBudget (g.pt n (g.above n x)) / x) + g.Qb n x) :=
    Real.exp_le_exp.2 (by unfold Qb; linarith [g.sum_y_sq n hx p, g.sum_yE_sq n p (x := x)])
  have := mul_le_mul_of_nonneg_right hexp hS
  linarith

lemma tendsto_pt_above {x : ℝ} (hax : g.a ≤ x) (hxb : x < g.b) :
    Tendsto (fun n => g.pt n (g.above n x)) atTop (𝓝 x) := by
  have hup : Tendsto (fun n => x + g.δ n) atTop (𝓝 x) := by
    simpa using (g.tendsto_δ).const_add x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n => (g.floor_succ_spec n hax hxb).2.1.le) fun n => (g.floor_succ_spec n hax hxb).2.2

lemma le_liminf_tail {x : ℝ} (hax : g.a ≤ x) (hxb : x < g.b) :
    ENNReal.ofReal (tailBound (1 / x)) ≤
      liminf (fun n => Measure.pi (g.lawFin n) {b | x < secondHighestBid b}) atTop := by
  have hx1 : 1 < x := g.one_lt_a.trans_le hax
  have hY : Tendsto (fun n => vBudget (g.pt n (g.above n x)) / x) atTop (𝓝 (vBudget x / x)) :=
    ((continuousAt_vBudget hx1).tendsto.comp (g.tendsto_pt_above hax hxb)).div_const x
  have hℓ : Tendsto (fun n => 1 - Real.exp (-(vBudget (g.pt n (g.above n x)) / x) + g.Qb n x) *
      (1 + vBudget (g.pt n (g.above n x)) / x)) atTop (𝓝 (tailBound (1 / x))) := by
    have := (((hY.neg.add (g.tendsto_Qb x)).rexp).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add hY)).const_sub (1 : ℝ)
    rw [add_zero, one_sub_exp_mul_eq hx1] at this
    exact this
  rw [← (ENNReal.tendsto_ofReal hℓ).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => g.tail_lower n hax hxb)
    (by isBoundedDefault) (by isBoundedDefault)

lemma highestBid_lower (n : ℕ) :
    ENNReal.ofReal (g.a * (1 - Real.exp (-(vBudget g.a / g.a) + g.Qb n g.a))) ≤
      ENNReal.ofReal g.a * Measure.pi (g.lawFin n) {b | g.a ≤ highestBid b} := by
  have ha0 : 0 < g.a := zero_lt_one.trans g.one_lt_a
  set p : ℕ → Prop := fun j => g.a ≤ g.pt n j
  have h := pi_le_highestBid_ge (g.lawFin n) ha0 (g.yE n g.a p)
    (fun i => g.yE_nonneg n ha0 p i) fun i => g.lawFin_Iio n ha0 i
  have hsum : ∑ i, g.yE n g.a p i = vBudget g.a / g.a := by
    rw [g.sum_yE n p, g.sum_y n p, g.sum_ge n, sub_self, zero_div, Nat.ceil_zero, Vg,
      ite_eq_left (by omega)]
    simp [pt]
  rw [hsum] at h
  rw [ENNReal.ofReal_mul ha0.le]
  gcongr
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
  have : Real.exp (-(vBudget g.a / g.a) + ∑ i, g.yE n g.a p i ^ 2) ≤
      Real.exp (-(vBudget g.a / g.a) + g.Qb n g.a) :=
    Real.exp_le_exp.2 (by unfold Qb; linarith [g.sum_y_sq n ha0 p, g.sum_yE_sq n p (x := g.a)])
  linarith

lemma eventually_le_highestBid {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop,
    ENNReal.ofReal (1 - η) ≤
      ENNReal.ofReal g.a * Measure.pi (g.lawFin n) {b | g.a ≤ highestBid b} := by
  have ha1 := g.one_lt_a
  have ha0 : 0 < g.a := zero_lt_one.trans ha1
  have hlim : Tendsto (fun n => g.a * (1 - Real.exp (-(vBudget g.a / g.a) + g.Qb n g.a))) atTop
      (𝓝 1) := by
    have := (((tendsto_const_nhds (x := -(vBudget g.a / g.a))).add
      (g.tendsto_Qb g.a)).rexp.const_sub
      (1 : ℝ)).const_mul g.a
    rw [add_zero, exp_neg_vBudget_div ha1, sub_sub_cancel, mul_inv_cancel₀ ha0.ne'] at this
    exact this
  filter_upwards [hlim.eventually (lt_mem_nhds (by linarith : 1 - η < 1))] with n hn
  exact (ENNReal.ofReal_le_ofReal hn.le).trans (g.highestBid_lower n)

/-- **A variant of Lemma 8 of Jin–Lu–Tang–Xiao.** For a grid with `1 < a < b`, the anonymous
reserve benchmarks of the grid instances satisfy the weak inequality
`ofReal (π²/6 - (a - 1) - 1/b) ≤ liminf (fun n => AR (lawFin n))`. The source proves, for its
own grid with `a = 1 + ε` and `b = 1 + 1/ε`, that reserve `a` earns at least `π²/6 - 3ε`
for all large `n`. -/
theorem le_liminf_anonymousReserveBenchmark :
    ENNReal.ofReal (π ^ 2 / 6 - (g.a - 1) - 1 / g.b) ≤
      liminf (fun n => anonymousReserveBenchmark (g.lawFin n)) atTop := by
  have ha0 : 0 < g.a := zero_lt_one.trans g.one_lt_a
  set X : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal g.a * Measure.pi (g.lawFin n) {b | g.a ≤ highestBid b}
  set Y : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ t in Set.Ioo g.a g.b, Measure.pi (g.lawFin n) {b | t < secondHighestBid b}
  have hXY : ∀ n, X n + Y n ≤ anonymousReserveBenchmark (g.lawFin n) := fun n => by
    have h1 := anonymousReserveRevenue_le_benchmark (g.lawFin n) ha0.le
    refine le_trans ?_ h1
    rw [anonymousReserveRevenue_eq _ ha0.le]
    exact add_le_add le_rfl (lintegral_mono_set Set.Ioo_subset_Ioi_self)
  have hY : ∫⁻ t in Set.Ioo g.a g.b, ENNReal.ofReal (tailBound (1 / t)) ≤ liminf Y atTop := by
    calc ∫⁻ t in Set.Ioo g.a g.b, ENNReal.ofReal (tailBound (1 / t))
        ≤ ∫⁻ t in Set.Ioo g.a g.b,
            liminf (fun n => Measure.pi (g.lawFin n) {b | t < secondHighestBid b}) atTop :=
          setLIntegral_mono' measurableSet_Ioo fun t ht => g.le_liminf_tail ht.1.le ht.2
      _ ≤ liminf Y atTop :=
          lintegral_liminf_le fun n => (antitone_pi_lt_secondHighestBid (g.lawFin n)).measurable
  -- `1 + liminf Y ≤ liminf AR`, by approximating `1` from below
  have hη : ∀ η : ℝ, 0 < η → ENNReal.ofReal (1 - η) + liminf Y atTop ≤
      liminf (fun n => anonymousReserveBenchmark (g.lawFin n)) atTop := by
    intro η hη0
    rw [← liminf_const_add atTop Y (ENNReal.ofReal (1 - η)) (by isBoundedDefault)
      (by isBoundedDefault)]
    refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [g.eventually_le_highestBid hη0] with n hn
    exact (add_le_add hn le_rfl).trans (hXY n)
  have hlim : Tendsto (fun η : ℝ => ENNReal.ofReal (1 - η) + liminf Y atTop) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (1 - 0) + liminf Y atTop)) :=
    (((ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)).add
      continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [sub_zero, ENNReal.ofReal_one] at hlim
  have h1 : 1 + liminf Y atTop ≤ liminf (fun n => anonymousReserveBenchmark (g.lawFin n)) atTop :=
    le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun η hη0 => hη η hη0)
  calc ENNReal.ofReal (π ^ 2 / 6 - (g.a - 1) - 1 / g.b)
      = ENNReal.ofReal (1 + (π ^ 2 / 6 - 1 - (g.a - 1) - 1 / g.b)) := by congr 1; ring
    _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (π ^ 2 / 6 - 1 - (g.a - 1) - 1 / g.b) :=
        ENNReal.ofReal_add_le
    _ ≤ 1 + liminf Y atTop := by
        rw [ENNReal.ofReal_one]
        exact add_le_add le_rfl ((basel_middle g.one_lt_a g.a_lt_b).trans hY)
    _ ≤ _ := h1

end ReserveGrid

/-- All ratios `AR/AP` over the asymmetric regular setting: nonempty finite markets
`μ : Fin (n + 1) → Measure ℝ` of independent values that are admissible (`IsAdmissible`:
probability laws with `μ i (Iio 0) = 0` and `0 < AP < ∞`) and each regular in the raw sense
`IsRegular` (raw revenue curve concave on `(0, 1]`). -/
def regularRatios : Set ℝ≥0∞ :=
  {r | ∃ (n : ℕ) (μ : Fin (n + 1) → Measure ℝ), IsAdmissible μ ∧ (∀ i, IsRegular (μ i)) ∧
    r = anonymousReserveBenchmark μ / anonymousPricingBenchmark μ}

lemma regularRatios_subset : regularRatios ⊆ generalRatios := by
  rintro r ⟨n, μ, h, -, rfl⟩
  exact ⟨n, μ, h, rfl⟩

lemma ReserveGrid.le_mem_regularRatios (g : ReserveGrid) (n : ℕ) :
    ∃ r ∈ regularRatios, anonymousReserveBenchmark (g.lawFin n) ≤ r := by
  refine ⟨_, ⟨gridIndexBound n, g.lawFin n,
    ⟨fun _ => inferInstance, g.lawFin_Iio_zero n, (g.anonymousPricingBenchmark_lawFin_pos n).ne',
      ne_top_of_le_ne_top ENNReal.one_ne_top (g.anonymousPricingBenchmark_lawFin_le_one n)⟩,
    g.lawFin_isRegular n, rfl⟩, ?_⟩
  calc anonymousReserveBenchmark (g.lawFin n) = anonymousReserveBenchmark (g.lawFin n) / 1 :=
        (div_one _).symm
    _ ≤ anonymousReserveBenchmark (g.lawFin n) / anonymousPricingBenchmark (g.lawFin n) :=
        ENNReal.div_le_div_left (g.anonymousPricingBenchmark_lawFin_le_one n) _

/-- **Theorem 2 of Jin–Lu–Tang–Xiao (asymmetric regular setting).** Over nonempty finite markets
of independent nonnegative values, each regular in the raw sense `IsRegular`, with
`0 < AP < ∞`, the supremum of `AR/AP` is `π²/6`. -/
theorem sSup_regularRatios : sSup regularRatios = ENNReal.ofReal (π ^ 2 / 6) := by
  refine le_antisymm (sSup_le fun _ hr => le_basel_of_mem_generalRatios
    (regularRatios_subset hr)) ?_
  have hbound : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ENNReal.ofReal (π ^ 2 / 6 - ε - ε) ≤ sSup regularRatios := by
    intro ε hε hε2
    let g : ReserveGrid := ⟨1 + ε, 1 / ε, by linarith, by
      rw [lt_div_iff₀ hε]; nlinarith⟩
    have h := g.le_liminf_anonymousReserveBenchmark
    have hg : π ^ 2 / 6 - (g.a - 1) - 1 / g.b = π ^ 2 / 6 - ε - ε := by
      simp only [g]; field_simp; ring
    rw [hg] at h
    refine h.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)))
    obtain ⟨r, hr, hle⟩ := g.le_mem_regularRatios n
    exact hle.trans (le_sSup hr)
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (π ^ 2 / 6 - ε - ε)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (π ^ 2 / 6 - 0 - 0))) :=
    ((ENNReal.continuous_ofReal.comp ((continuous_const.sub continuous_id).sub
      continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [sub_zero, sub_zero] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  exact hbound ε hε.1 hε.2

/-! ### The i.i.d. witness is not regular -/

lemma witnessCDFFun_one_eq {x c : ℝ} (hx : 1 < x) (hc0 : 0 ≤ c) (hc : c ^ 2 = 1 - x⁻¹) :
    witnessCDFFun 1 x = c := by
  rw [witnessCDFFun, max_eq_left hx.le, ← hc]
  exact Real.pow_rpow_inv_natCast hc0 (by norm_num)

lemma witnessCDFFun_lt_of_lt {N : ℕ} {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) :
    witnessCDFFun N x < witnessCDFFun N y := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [witnessCDFFun, witnessCDFFun, max_eq_left hx, max_eq_left (hx.trans hxy.le)]
  exact Real.rpow_lt_rpow (witness_base_nonneg x |>.trans_eq (by rw [max_eq_left hx]))
    (sub_lt_sub_left (inv_strictAnti₀ hx0 hxy) 1) (witness_exp_pos N)

lemma acceptProb_witnessLaw (N : ℕ) (x : ℝ) :
    acceptProb (witnessLaw N) x = 1 - witnessCDFFun N x := by
  rw [acceptProb, ← Set.compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ,
    measureReal_def, witnessLaw_Iio,
    ENNReal.toReal_ofReal
      (show 0 ≤ witnessCDFFun N x from Real.rpow_nonneg (witness_base_nonneg x) _)]

/-- For a price `p > 1` with `witnessCDFFun 1 p = 1 - q`, the raw revenue curve of the
two-bidder witness law is `revenueCurve (witnessLaw 1) q = q * p`. -/
lemma revenueCurve_witnessLaw_one {q p : ℝ} (hp : 1 < p)
    (hF : witnessCDFFun 1 p = 1 - q) : revenueCurve (witnessLaw 1) q = q * p := by
  have hset : {x | q ≤ acceptProb (witnessLaw 1) x} = Set.Iic p := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, acceptProb_witnessLaw]
    constructor
    · intro h
      by_contra hxp
      push Not at hxp
      have := witnessCDFFun_lt_of_lt (N := 1) hp.le hxp
      linarith
    · intro hxp
      have := monotone_witnessCDFFun 1 hxp
      linarith
  rw [revenueCurve, quantilePrice, hset, csSup_Iic]

/-- The law `witnessLaw 1` of the two-bidder member of the i.i.d. witness family is **not**
regular in the raw sense: `¬ IsRegular (witnessLaw 1)`. -/
theorem not_isRegular_witnessLaw_one : ¬ IsRegular (witnessLaw 1) := by
  intro hR
  -- the raw revenue curve is `4/7, 3/5, 2/3` at `1/4, 1/3, 1/2`; `3/5` lies below the chord
  -- value `38/63` at `1/3`
  have h1 := revenueCurve_witnessLaw_one (q := 1 / 4) (p := 16 / 7) (by norm_num)
    (by rw [witnessCDFFun_one_eq (c := 3 / 4) (by norm_num) (by norm_num) (by norm_num)]; norm_num)
  have h2 := revenueCurve_witnessLaw_one (q := 1 / 3) (p := 9 / 5) (by norm_num)
    (by rw [witnessCDFFun_one_eq (c := 2 / 3) (by norm_num) (by norm_num) (by norm_num)]; norm_num)
  have h3 := revenueCurve_witnessLaw_one (q := 1 / 2) (p := 4 / 3) (by norm_num)
    (by rw [witnessCDFFun_one_eq (c := 1 / 2) (by norm_num) (by norm_num) (by norm_num)]; norm_num)
  have hc := hR.2 (show (1 / 4 : ℝ) ∈ Set.Ioc 0 1 by norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Ioc 0 1 by norm_num) (show (0 : ℝ) ≤ 2 / 3 by norm_num)
    (show (0 : ℝ) ≤ 1 / 3 by norm_num) (show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num)
  simp only [smul_eq_mul] at hc
  have hmid : (2 / 3 : ℝ) * (1 / 4) + 1 / 3 * (1 / 2) = 1 / 3 := by norm_num
  rw [hmid, h1, h2, h3] at hc
  norm_num at hc

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
