/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Cost identification from observations of quantity competition -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CournotCostIdentification

open Finset

/-- **Profit from a unilateral quantity deviation.** At observed quantity $q$ the market
price is $P$. Holding rivals' quantities fixed, deviating to $y$ changes the price to
$P-b(y-q)$, and producing $y$ costs $cy+dy^2/2$. For arbitrary real inputs the payoff is
$y(P-b(y-q))-cy-dy^2/2$. The sign conditions on $b$, $c$ and $d$ and the capacity constraint
belong to `identify`, not to this formula.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, defines a pure Nash
best-response test. The affine-demand profit for this identification model is defined here. -/
def profit (P b c d q y : ℝ) := y * (P - b * (y - q)) - c * y - d * y ^ 2 / 2

private theorem best (P b c d q H : ℝ) (hb : 0 < b) (hd : 0 ≤ d) (qn : 0 ≤ q) (qc : q ≤ H) :
    (∀ y ∈ Set.Icc 0 H, profit P b c d q y ≤ profit P b c d q q) ↔
      (q < H → P - (b + d) * q ≤ c) ∧ (0 < q → c ≤ P - (b + d) * q) := by
  let g := P - (b + d) * q - c; let k := b + d / 2
  have kp : 0 < k := by dsimp [k]; linarith
  have diff (y) : profit P b c d q y - profit P b c d q q=(y - q) * (g - k * (y - q)) := by
    dsimp [profit, g, k]; ring
  constructor
  · intro opt; constructor
    · intro slack; by_contra! h; have gg : 0 < g := by dsimp [g]; linarith
      let t := min (H - q) (g / (2 * k))
      have tp : 0 < t := lt_min (sub_pos.mpr slack) (div_pos gg (by positivity))
      have t₁ : t ≤ H - q := min_le_left ..
      have t₂ : t * (2 * k) ≤ g := (le_div_iff₀ (by positivity)).1 (min_le_right ..)
      have w := opt (q + t) ⟨by linarith, by linarith⟩
      have z := diff (q + t); rw [add_sub_cancel_left] at z
      linarith [mul_pos tp (by linarith : 0 < g - k * t)]
    · intro pos; by_contra! h; have gg : 0 < -g := by dsimp [g]; linarith
      let t := min q (-g / (2 * k))
      have tp : 0 < t := lt_min pos (div_pos gg (by positivity))
      have t₁ : t ≤ q := min_le_left ..
      have t₂ : t * (2 * k) ≤ -g := (le_div_iff₀ (by positivity)).1 (min_le_right ..)
      have w := opt (q - t) ⟨by linarith, by linarith⟩
      have z := diff (q - t); have eq : q - t - q = -t := by ring
      rw [eq] at z
      linarith [mul_pos_of_neg_of_neg (neg_neg_of_pos tp) (by linarith : g - k * (-t)<0)]
  · rintro ⟨lo, hi⟩ y ⟨yn, yc⟩; have z := diff y
    rcases lt_trichotomy y q with l|e|r
    · have ub := hi (yn.trans_lt l); have ng : 0 ≤ g := by dsimp [g]; linarith
      have p := mul_nonpos_of_nonneg_of_nonpos kp.le (sub_nonpos.mpr l.le)
      linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l.le) (sub_nonneg.mpr (p.trans ng))]
    · simp [e]
    · have lb := lo (r.trans_le yc); have ng : g ≤ 0 := by dsimp [g]; linarith
      have p := mul_nonneg kp.le (sub_nonneg.mpr r.le)
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr r.le) (sub_nonpos.mpr (ng.trans p))]

/-- **Identification from capped quantity observations.** Across finitely many nonempty
markets let $0≤q_i≤H_i$ be the observed output and capacity, $P_i$ the observed price,
and $b_i>0$ the slope magnitude of inverse demand. For a proposed common cost curvature
$d≥0$ put $z_i=P_i-(b_i+d)q_i$. A nonnegative marginal-cost intercept $c$ rationalizes
all observations exactly when it is at least every $z_i$ with $q_i<H_i$ and at most every
$z_i$ with $q_i>0$. Thus $d$ is feasible precisely when each upper bound is nonnegative
and dominates each lower bound. If feasible, the maximum of zero and all lower bounds is
the least intercept. A zero-capacity observation imposes neither bound.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
deviations. The cross-market identification and least intercept are proved here. -/
theorem identify {I : Type*} [Fintype I] [Nonempty I] (P b q H : I → ℝ) (d : ℝ)
    (hb : ∀ i, 0 < b i) (hd : 0 ≤ d) (fit : ∀ i, q i ∈ Set.Icc 0 (H i)) :
    let z := fun i => P i - (b i + d) * q i
    let ok := fun c => 0 ≤ c ∧ ∀ i y, y ∈ Set.Icc 0 (H i) →
      profit (P i) (b i) c d (q i) y ≤ profit (P i) (b i) c d (q i) (q i)
    let L := univ.sup' univ_nonempty (fun i => if q i<H i then max 0 (z i) else 0)
    (∀ c, ok c ↔ L ≤ c ∧ ∀ i, 0 < q i → c ≤ z i) ∧
      ((∃ c, ok c) ↔ ∀ j, 0 < q j → 0 ≤ z j ∧ ∀ i, q i<H i → z i ≤ z j) ∧
      ((∃ c, ok c) → IsLeast {c : ℝ | ok c} L) := by
  classical
  intro z ok L
  let v := fun i => if q i<H i then max 0 (z i) else 0
  have le (i) : v i ≤ L := le_sup' v (mem_univ i)
  have nn : 0 ≤ L := by
    obtain ⟨i⟩ := ‹Nonempty I›; have l := le i; dsimp [v] at l; split_ifs at l <;> grind
  have lower (i) (hi : q i<H i) : z i ≤ L := by have h := le i; simpa [v, hi, nn] using h
  have rule (c) : ok c ↔ L ≤ c ∧ ∀ i, 0 < q i → c ≤ z i := by
    constructor
    · rintro ⟨nc, h⟩; have r i := (best _ _ _ _ _ _ (hb i) hd (fit i).1 (fit i).2).1 (h i)
      refine ⟨sup'_le _ _ fun i _ => ?_, fun i => (r i).2⟩
      split_ifs with hi
      · exact max_le nc ((r i).1 hi)
      · exact nc
    · rintro ⟨lc, up⟩; refine ⟨nn.trans lc, fun i => ?_⟩
      exact (best _ _ _ _ _ _ (hb i) hd (fit i).1 (fit i).2).2 ⟨fun h => (lower i h).trans lc, up i⟩
  refine ⟨rule,⟨?_, ?_⟩, ?_⟩
  · rintro ⟨c, h⟩ j hj; obtain ⟨lo, up⟩ := (rule c).1 h
    exact ⟨nn.trans (lo.trans (up j hj)), fun i hi => (lower i hi).trans (lo.trans (up j hj))⟩
  · intro test; refine ⟨L, (rule L).2 ⟨le_rfl, ?_⟩⟩; intro j hj
    apply sup'_le; intro i _; split_ifs with hi
    · exact max_le (test j hj).1 ((test j hj).2 i hi)
    · exact (test j hj).1
  · rintro ⟨c, h⟩; obtain ⟨lc, up⟩ := (rule c).1 h
    exact ⟨(rule L).2 ⟨le_rfl, fun i hi => lc.trans (up i hi)⟩, fun _ w => ((rule _).1 w).1⟩

end MathlibExt.GameTheory.CournotCostIdentification
