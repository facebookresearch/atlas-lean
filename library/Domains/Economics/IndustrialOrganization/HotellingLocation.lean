/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Location competition on the unit interval

Each firm sells the same good at the same fixed price. A unit mass of customers is uniform on
$[0,1]$. The nearest firms split each customer's unit of demand equally. The ordered list of
rivals counts firms with multiplicity, not merely occupied locations.

Source: S. Hayashi and N. Tsuge, [*Necessary and sufficient condition for equilibrium of the Hotelling model*](https://arxiv.org/pdf/1907.06200),
arXiv:1907.06200v1, 14 July 2019, §1, (1.1), Definition 1.1 and Theorem 1.1(i)–(ii).
-/

@[expose] public section

namespace Economics.HotellingLocation

open Set MeasureTheory

/-- **Demand for one vendor in a linear city.** Consumers have unit Lebesgue density on
$[0,1]$. A vendor at $x$ faces a finite list of competing locations, with a separate entry for
every rival even when some coincide. A customer buys from the nearest vendor; a tie divides
that customer's demand equally among all vendors at the least distance. Integrating the focal
vendor's share gives its sales. The location game restricts every vendor to $[0,1]$.

Source: S. Hayashi and N. Tsuge, [arXiv:1907.06200v1](https://arxiv.org/pdf/1907.06200),
14 July 2019, §1, (1.1), p. 1. -/
noncomputable def sales (x : ℝ) (r : List ℝ) : ℝ :=
  ∫ y : ℝ, if y ∈ Icc (0 : ℝ) 1 ∧ ∀ b ∈ r, |y - x| ≤ |y - b| then
    ((r.countP (fun b => decide (|y - x| = |y - b|)) : ℝ) + 1)⁻¹ else 0

/-- **The left end of the customers of a vendor.** For a vendor at $x$ and a list of rivals, this is
the largest midpoint between $x$ and a rival on its left, and $0$ if that midpoint is negative or
there is no such rival.

Source: introduced here, as notation. -/
noncomputable def lo (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | b :: r => if b < x then max ((x + b) / 2) (lo x r) else lo x r

/-- **The right end of the customers of a vendor.** For a vendor at $x$ and a list of rivals, this
is the smallest midpoint between $x$ and a rival on its right, and $1$ if that midpoint exceeds $1$
or there is no such rival.

Source: introduced here, as notation. -/
noncomputable def hi (x : ℝ) : List ℝ → ℝ
  | [] => 1
  | b :: r => if x < b then min ((x + b) / 2) (hi x r) else hi x r

private theorem near_iff (x b y : ℝ) : |y - x| ≤ |y - b| ↔
    (b < x → (x + b) / 2 ≤ y) ∧ (x < b → y ≤ (x + b) / 2) := by
  rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
  rcases lt_trichotomy b x with hb | rfl | hb
  · simp only [hb, true_implies, not_lt.mpr hb.le, false_implies, and_true]
    constructor
    · intro h; by_contra! e; nlinarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr e)]
    · intro h; nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr h)]
  · simp
  · simp only [hb, true_implies, not_lt.mpr hb.le, false_implies, true_and]
    constructor
    · intro h; by_contra! e; nlinarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr e)]
    · intro h; nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr h)]

private theorem cell (x y : ℝ) (r : List ℝ) :
    (y ∈ Icc (0 : ℝ) 1 ∧ ∀ b ∈ r, |y - x| ≤ |y - b|) ↔ y ∈ Icc (lo x r) (hi x r) := by
  induction r with
  | nil => simp [lo, hi]
  | cons b r ih =>
    have h : (y ∈ Icc (0 : ℝ) 1 ∧ ∀ z ∈ b::r, |y - x| ≤ |y - z|) ↔
        |y - x| ≤ |y - b| ∧ (y ∈ Icc (0 : ℝ) 1 ∧ ∀ z ∈ r, |y - x| ≤ |y - z|) := by
      simp only [List.forall_mem_cons]; tauto
    rw [h, ih, near_iff]; simp only [mem_Icc, lo, hi]
    rcases lt_trichotomy b x with hb|rfl|hb
    · simp only [hb, not_lt.mpr hb.le, ite_true, ite_false, true_implies,
        false_implies, and_true, max_le_iff]; tauto
    · simp
    · simp only [hb, not_lt.mpr hb.le, ite_true, ite_false, true_implies, false_implies,
        true_and, le_min_iff]; tauto

/-- **Sales in closed form.** A vendor at $x$ against a finite list $r$ of rivals sells the length
of the interval of its customers, between the two ends above, or $0$ if that interval is empty,
divided by the number of vendors at $x$, itself included.

Source: derived here, for the sales of S. Hayashi and N. Tsuge,
[arXiv:1907.06200v1](https://arxiv.org/pdf/1907.06200), 14 July 2019, §1, (1.1), p. 1. -/
theorem calc_sales (x : ℝ) (r : List ℝ) : sales x r =
    max (hi x r - lo x r) 0 / ((r.count x : ℝ) + 1) := by
  classical
  let bad := (r.map fun b => (x + b) / 2).toFinset
  have ae : ∀ᵐ y : ℝ, y ∉ bad := by
    rw [ae_iff]
    simpa only [not_not, Finset.setOfPred_mem] using bad.finite_toSet.measure_zero volume
  unfold sales
  calc
    _ = (∫ y : ℝ, (Icc (lo x r) (hi x r)).indicator
        (fun _ => ((r.count x : ℝ) + 1)⁻¹) y) := by
      apply integral_congr_ae
      filter_upwards [ae] with y hy
      have cnt : r.countP (fun b => decide (|y - x| = |y - b|)) = r.count x := by
        rw [List.count_eq_countP]; apply List.countP_congr
        intro b hb
        by_cases h : b = x
        · simp [h]
        · have neq : |y - x| ≠ |y - b| := by
            intro e; have sq := congrArg (· ^ 2) e; simp only [sq_abs] at sq
            have fac : (b - x) * (2 * y - (x + b)) = 0 := by nlinarith
            have mid : y = (x + b) / 2 := by
              rcases mul_eq_zero.mp fac with f|f
              · exact (h (sub_eq_zero.mp f)).elim
              · linarith
            exact hy (List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, hb, mid.symm⟩))
          simp [neq, h]
      by_cases h : y ∈ Icc (lo x r) (hi x r)
      · rw [ite_eq_left ((cell x y r).mpr h), Set.indicator_of_mem h, cnt]
      · rw [ite_eq_right (mt (cell x y r).mp h), Set.indicator_of_notMem h]
    _ = _ := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc]
      rfl

/-- **Optimality against fixed competitors.** A vendor at $x\in[0,1]$ is best responding when
no relocation within the closed unit interval yields more sales. The other vendors keep their
locations, customers are uniformly distributed, and the closest vendors share demand equally.

Source: Hayashi and Tsuge, [arXiv:1907.06200v1](https://arxiv.org/pdf/1907.06200),
14 July 2019, §1, Definition 1.1, p. 2; this predicate expresses one vendor's inequalities. -/
def Best (x : ℝ) (r : List ℝ) : Prop := ∀ y ∈ Icc (0 : ℝ) 1, sales y r ≤ sales x r

/-- **Sales against one competitor.** Two vendors pick points $x,b$ of the unit interval.
Customers are uniform there, choose the nearer vendor, and divide a tie equally. A vendor
left of its rival serves the interval up to their midpoint. A vendor on the right serves
the interval from the midpoint to $1$, and coincident vendors each receive half the market.

Source: Hayashi and Tsuge, [arXiv:1907.06200v1](https://arxiv.org/pdf/1907.06200),
14 July 2019, §1, (1.1), and §3, proof of Theorem 1.1(i), p. 6. The three cases of this
payoff identity are derived here from the demand integral. -/
theorem sales_one (x b : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    sales x [b] = if x < b then (x + b) / 2 else if b < x then 1 - (x + b) / 2 else 1 / 2 := by
  rw [calc_sales]; have nn : 0 ≤ (x + b) / 2 := by linarith [hx.1, hb.1]
  have le : (x + b) / 2 ≤ 1 := by linarith [hx.2, hb.2]
  rcases lt_trichotomy x b with h|rfl|h
  · simp [lo, hi, h, not_lt.mpr h.le, h.ne', min_eq_left le, max_eq_left nn]
  · norm_num [lo, hi]
  · simp [lo, hi, h, not_lt.mpr h.le, h.ne, max_eq_left nn, max_eq_left (sub_nonneg.mpr le)]

private theorem between_rivals {a b c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (opt : Best a [b, c]) : min b c ≤ a ∧ a ≤ max b c := by
  have left (x) (hx : 0 ≤ x) (hlt : x < min b c) : sales x [b, c] = (x + min b c) / 2 := by
    rw [calc_sales]; have h₁ := (lt_min_iff.mp hlt).1; have h₂ := (lt_min_iff.mp hlt).2
    rcases le_total b c with h|h <;>
      simp [lo, hi, ne_of_gt h₁, ne_of_gt h₂, h₁, h₂, not_lt.mpr h₁.le,
        not_lt.mpr h₂.le, min_def, max_def] <;> split_ifs <;> linarith [hb.1, hb.2]
  have right (x) (hx : x ≤ 1) (hlt : max b c < x) : sales x [b, c] = 1 - (x + max b c) / 2 := by
    rw [calc_sales]; have h₁ := (max_lt_iff.mp hlt).1; have h₂ := (max_lt_iff.mp hlt).2
    rcases le_total b c with h|h <;>
      simp [lo, hi, ne_of_lt h₁, ne_of_lt h₂, h₁, h₂, not_lt.mpr h₁.le,
        not_lt.mpr h₂.le, max_def] <;> split_ifs <;> linarith [hb.1, hb.2]
  constructor
  · by_contra! h
    let y := (a + min b c) / 2
    have hy : a < y := by dsimp [y]; linarith
    have hy' : y < min b c := by dsimp [y]; linarith
    have d := opt y ⟨ha.1.trans hy.le, hy'.le.trans ((min_le_left _ _).trans hb.2)⟩
    rw [left _ (ha.1.trans hy.le) hy', left _ ha.1 h] at d; linarith
  · by_contra! h
    let y := (max b c + a) / 2
    have hy : y < a := by dsimp [y]; linarith
    have hy' : max b c < y := by dsimp [y]; linarith
    have d := opt y ⟨hb.1.trans ((le_max_left _ _).trans hy'.le), hy.le.trans ha.2⟩
    rw [right _ (hy.le.trans ha.2) hy', right _ ha.2 h] at d; linarith

private theorem midpoint_mem {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    (a + b) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

/-- **Two vendors must meet at the midpoint.** Two sellers choose sites on $[0,1]$ and seek
as many customers as possible. Consumers are uniform, choose the nearer site, and split their
purchases equally at a tie. Neither seller can increase sales by changing location alone
exactly when both locations equal $1/2$.

Source: S. Hayashi and N. Tsuge, [*Necessary and sufficient condition for equilibrium of the Hotelling model*](https://arxiv.org/pdf/1907.06200),
arXiv:1907.06200v1, 14 July 2019, §1, Theorem 1.1(i), equation (1.3), p. 2. -/
theorem two_best_iff {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    Best a [b] ∧ Best b [a] ↔ a = 1 / 2 ∧ b = 1 / 2 := by
  have half : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
  have coll {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (h : x < y) :
      ¬Best x [y] := by
    intro opt
    have d := opt _ (midpoint_mem hx hy)
    rw [sales_one _ _ (midpoint_mem hx hy) hy, sales_one _ _ hx hy] at d
    rw [ite_eq_left (by linarith : (x + y) / 2 < y), ite_eq_left h] at d; linarith
  constructor
  · rintro ⟨op, oq⟩
    obtain rfl : a = b := le_antisymm (le_of_not_gt fun h => coll hb ha h oq)
      (le_of_not_gt fun h => coll ha hb h op)
    have d := op _ half; rw [sales_one _ _ half ha, sales_one _ _ ha ha] at d
    rcases lt_trichotomy a (1 / 2) with h|h|h
    · simp only [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), lt_irrefl, ite_false] at d; linarith
    · exact ⟨h, h⟩
    · simp only [ite_eq_left h, lt_irrefl, ite_false] at d; linarith
  · rintro ⟨rfl, rfl⟩; suffices h : Best (1 / 2) [1 / 2] by exact ⟨h, h⟩
    intro y hy; rw [sales_one _ _ hy half, sales_one _ _ half half]; split_ifs <;> linarith

/-- **Three vendors admit no pure location equilibrium.** All three choose points of the closed
unit interval and maximize their sales. Consumers with uniform density buy from a closest
seller, dividing a tie equally among all closest sellers. Whatever the three choices, some
seller can improve by relocating while the other two stay put.

Source: Hayashi and Tsuge, [arXiv:1907.06200v1](https://arxiv.org/pdf/1907.06200),
14 July 2019, §1, Theorem 1.1(ii), equation (1.4), p. 2. -/
theorem not_three_best {a b c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) : ¬(Best a [b, c] ∧ Best b [a, c] ∧ Best c [a, b]) := by
  rintro ⟨A, B, C⟩
  obtain ⟨a₁, a₂⟩ := between_rivals ha hb A
  obtain ⟨b₁, b₂⟩ := between_rivals hb ha B
  obtain ⟨c₁, c₂⟩ := between_rivals hc ha C
  have eq : a = b ∧ a = c := by grind
  obtain ⟨rfl, rfl⟩ := eq
  have same : sales a [a, a] = 1 / 3 := by rw [calc_sales]; norm_num [lo, hi]
  by_cases h : 1 / 2 ≤ a
  · have hlt : a / 2 < a := by linarith
    have d := A (a / 2) ⟨by linarith [ha.1], by linarith [ha.2]⟩
    rw [same, calc_sales] at d
    simp [lo, hi, hlt, not_lt.mpr hlt.le, hlt.ne', min_def, max_def] at d
    split_ifs at d <;> linarith [ha.1, ha.2]
  · have hlt : a < (a + 1) / 2 := by linarith
    have d := A ((a + 1) / 2) ⟨by linarith [ha.1], by linarith [ha.2]⟩
    rw [same, calc_sales] at d
    simp [lo, hi, hlt, not_lt.mpr hlt.le, hlt.ne, max_def] at d
    split_ifs at d <;> linarith [ha.1, ha.2]

end Economics.HotellingLocation
