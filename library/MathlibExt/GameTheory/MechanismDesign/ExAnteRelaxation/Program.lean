/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # The ex ante relaxation as a program over sale probabilities

Selling one item to finitely many bidders, the *ex ante relaxation* replaces the ex post
constraint "at most one bidder wins at every profile" by the constraint "the probabilities
`q i` with which the bidders win sum to at most one". Given for each bidder a curve `R i`
on `[0, 1]` (in applications a revenue curve, `R i q` being the best revenue obtainable from
bidder `i` alone when selling to it with probability `q`), the ex ante revenue is

`EAR(R) = sup { ∑ i, R i (q i) | q i ≥ 0, ∑ i, q i ≤ 1 }`

(Alaei, Hartline, Niazadeh, Pountourakis and Yuan, *Games Econ. Behav.* 118 (2019); program (3)
of §2 in the author version arXiv:1507.02615, there written with `max`). Here the supremum is
`sSup` in `ℝ`, which is `0` by convention when the objective values are not bounded above.

This file treats the program alone: the supremum, the comparison lemmas used to bound it, and
attainment of the supremum when every curve is continuous on `[0, 1]`. A *relaxation* is a
number, not a mechanism: the feasible point `(1/2, 1/2)` of the two-uniform example
(`exAnteRevenue_uniformTwo`) corresponds to posting price `1/2` to each of two bidders
separately, which sells two items whenever both values exceed `1/2`.

## Main definitions and results

* `IsExAnteFeasible q`: `q i ≥ 0` for all `i` and `∑ i, q i ≤ 1`.
* `exAnteRevenue R`: the supremum of `∑ i, R i (q i)` over feasible `q`.
* `sum_le_exAnteRevenue` (when the values are bounded above), `exAnteRevenue_le`: the two
  order lemmas for the supremum.
* `exists_eq_exAnteRevenue`: with curves continuous on `[0, 1]` the supremum is a maximum.
* `exAnteRevenue_uniformTwo`: with two copies of `q ↦ q (1 - q)` the value is `1/2`;
  `uniformTwo_half_attains`: `(1/2, 1/2)` attains it; `uniformTwo_eq_half_of_attains`: no other
  point does.
* `exAnteRevenue_jump_not_attained`: a concave curve on `[0, 1]` that drops at `q = 1` has
  ex ante revenue `1` that no feasible point attains, so `sup` cannot be read as `max`
  without a continuity hypothesis.
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open Set Finset

variable {ι : Type*} [Fintype ι]

/-- **Ex ante feasibility.** The sale probabilities `q` are nonnegative and sum to at most
one (the constraints of program (3) of Alaei et al., author version, §2). -/
def IsExAnteFeasible (q : ι → ℝ) : Prop := (∀ i, 0 ≤ q i) ∧ ∑ i, q i ≤ 1

/-- A feasible coordinate lies in `[0, 1]`. -/
theorem IsExAnteFeasible.mem_Icc {q : ι → ℝ} (hq : IsExAnteFeasible q) (i : ι) :
    q i ∈ Icc (0 : ℝ) 1 := by
  classical
  refine ⟨hq.1 i, ?_⟩
  calc q i ≤ ∑ j, q j :=
        Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ i)
    _ ≤ 1 := hq.2

/-- The zero vector is feasible. -/
theorem isExAnteFeasible_zero : IsExAnteFeasible (0 : ι → ℝ) := by
  refine ⟨fun _ => le_rfl, ?_⟩
  simp

/-- The objective values of the ex ante program: the set of sums `∑ i, R i (q i)` over ex ante
feasible `q`. -/
def exAnteValues (R : ι → ℝ → ℝ) : Set ℝ :=
  (fun q : ι → ℝ => ∑ i, R i (q i)) '' {q | IsExAnteFeasible q}

/-- **Ex ante revenue.** `sSup` in `ℝ` of the values `∑ i, R i (q i)` over ex ante feasible `q`
(program (3) of Alaei et al., author version, §2). The set is never empty, so when it is bounded
above this is its least upper bound; when it is not bounded above the value is `0` by the
convention for `sSup` in `ℝ`, not a supremum. `sum_le_exAnteRevenue` and `exAnteRevenue_mono`
therefore assume a bound above, which holds when each `R i` is bounded above on `[0, 1]`
(`bddAbove_exAnteValues`); `exAnteRevenue_le` needs none. -/
noncomputable def exAnteRevenue (R : ι → ℝ → ℝ) : ℝ := sSup (exAnteValues R)

theorem exAnteValues_nonempty (R : ι → ℝ → ℝ) : (exAnteValues R).Nonempty :=
  ⟨_, ⟨0, isExAnteFeasible_zero, rfl⟩⟩

/-- If each curve is bounded above on `[0, 1]`, the objective values are bounded above. -/
theorem bddAbove_exAnteValues {R : ι → ℝ → ℝ} (h : ∀ i, BddAbove (R i '' Icc 0 1)) :
    BddAbove (exAnteValues R) := by
  choose M hM using h
  refine ⟨∑ i, M i, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact Finset.sum_le_sum fun i _ => hM i ⟨q i, hq.mem_Icc i, rfl⟩

/-- **Every feasible point is below the ex ante revenue, when the values are bounded above.**
If the objective values are bounded above (for instance when each `R i` is bounded above on
`[0, 1]`, `bddAbove_exAnteValues`), every ex ante feasible `q` satisfies
`∑ i, R i (q i) ≤ exAnteRevenue R`. Without the bound the conclusion can fail, since the value is
then `0`. -/
theorem sum_le_exAnteRevenue {R : ι → ℝ → ℝ} (hR : BddAbove (exAnteValues R)) {q : ι → ℝ}
    (hq : IsExAnteFeasible q) : ∑ i, R i (q i) ≤ exAnteRevenue R :=
  le_csSup hR ⟨q, hq, rfl⟩

/-- **A bound on every feasible point bounds the ex ante revenue.** If
`∑ i, R i (q i) ≤ c` for every ex ante feasible `q`, then `exAnteRevenue R ≤ c`. No bound above
is assumed separately; the hypothesis provides one. -/
theorem exAnteRevenue_le {R : ι → ℝ → ℝ} {c : ℝ}
    (h : ∀ q, IsExAnteFeasible q → ∑ i, R i (q i) ≤ c) : exAnteRevenue R ≤ c := by
  refine csSup_le (exAnteValues_nonempty R) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact h q hq

/-- **Monotonicity in the curves.** If `R i q ≤ S i q` for every `i` and every `q ∈ [0, 1]`, and
the objective values of `S` are bounded above, then `exAnteRevenue R ≤ exAnteRevenue S`. -/
theorem exAnteRevenue_mono {R S : ι → ℝ → ℝ} (hS : BddAbove (exAnteValues S))
    (h : ∀ i, ∀ q ∈ Icc (0 : ℝ) 1, R i q ≤ S i q) : exAnteRevenue R ≤ exAnteRevenue S :=
  exAnteRevenue_le fun q hq =>
    (Finset.sum_le_sum fun i _ => h i (q i) (hq.mem_Icc i)).trans (sum_le_exAnteRevenue hS hq)

/-- The feasible set is compact. -/
theorem isCompact_setOf_isExAnteFeasible : IsCompact {q : ι → ℝ | IsExAnteFeasible q} := by
  have hsub : {q : ι → ℝ | IsExAnteFeasible q} ⊆ Set.pi univ fun _ => Icc (0 : ℝ) 1 :=
    fun q hq i _ => hq.mem_Icc i
  refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
  have h1 : IsClosed {q : ι → ℝ | ∀ i, 0 ≤ q i} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {q : ι → ℝ | ∑ i, q i ≤ 1} :=
    isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  exact h1.inter h2

/-- **The supremum is attained for continuous curves.** If every `R i` is continuous on
`[0, 1]`, some feasible `q` attains the ex ante revenue. -/
theorem exists_eq_exAnteRevenue {R : ι → ℝ → ℝ} (hR : ∀ i, ContinuousOn (R i) (Icc 0 1)) :
    ∃ q, IsExAnteFeasible q ∧ ∑ i, R i (q i) = exAnteRevenue R := by
  have hcont : ContinuousOn (fun q : ι → ℝ => ∑ i, R i (q i)) {q | IsExAnteFeasible q} := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (hR i).comp (continuous_apply i).continuousOn fun q hq => hq.mem_Icc i
  obtain ⟨q, hq, hmax⟩ := isCompact_setOf_isExAnteFeasible.exists_isMaxOn
    ⟨0, isExAnteFeasible_zero⟩ hcont
  refine ⟨q, hq, le_antisymm ?_ (exAnteRevenue_le fun q' hq' => hmax hq')⟩
  have hbdd : BddAbove (exAnteValues R) := by
    refine ⟨∑ i, R i (q i), ?_⟩
    rintro _ ⟨q', hq', rfl⟩
    exact hmax hq'
  exact sum_le_exAnteRevenue hbdd hq

/-! ### Two uniform bidders -/

/-- The revenue curve `q ↦ q (1 - q)` of the uniform law on `[0, 1]`. -/
def uniformRevenueCurve (q : ℝ) : ℝ := q * (1 - q)

theorem uniformRevenueCurve_le (q : ℝ) : uniformRevenueCurve q ≤ 1 / 4 := by
  unfold uniformRevenueCurve; nlinarith [sq_nonneg (q - 1 / 2)]

/-- **Ex ante revenue of two uniform bidders.** With two copies of `q ↦ q (1 - q)` the ex ante
revenue is `1/2`. -/
theorem exAnteRevenue_uniformTwo :
    exAnteRevenue (fun _ : Fin 2 => uniformRevenueCurve) = 1 / 2 := by
  refine le_antisymm (exAnteRevenue_le fun q _ => ?_) ?_
  · simp only [Fin.sum_univ_two]
    linarith [uniformRevenueCurve_le (q 0), uniformRevenueCurve_le (q 1)]
  · have hq : IsExAnteFeasible (fun _ : Fin 2 => (1 / 2 : ℝ)) := by
      refine ⟨fun _ => by norm_num, ?_⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hbdd : BddAbove (exAnteValues fun _ : Fin 2 => uniformRevenueCurve) :=
      bddAbove_exAnteValues fun _ => ⟨1 / 4, by
        rintro _ ⟨q, _, rfl⟩; exact uniformRevenueCurve_le q⟩
    have := sum_le_exAnteRevenue hbdd hq
    simp only [Fin.sum_univ_two, uniformRevenueCurve] at this
    linarith

/-- **`(1/2, 1/2)` is an optimum of the two-uniform program.** With two copies of
`q ↦ q (1 - q)`, the point `(1/2, 1/2)` is ex ante feasible and its objective equals the ex ante
revenue. Uniqueness is `uniformTwo_eq_half_of_attains`. -/
theorem uniformTwo_half_attains :
    IsExAnteFeasible (fun _ : Fin 2 => (1 / 2 : ℝ)) ∧
      ∑ i : Fin 2, uniformRevenueCurve ((fun _ : Fin 2 => (1 / 2 : ℝ)) i) =
        exAnteRevenue (fun _ : Fin 2 => uniformRevenueCurve) := by
  refine ⟨⟨fun _ => by norm_num, ?_⟩, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  · rw [exAnteRevenue_uniformTwo]
    simp only [Fin.sum_univ_two, uniformRevenueCurve]; norm_num

/-- **The two-uniform optimum is unique.** Any point `q : Fin 2 → ℝ`, feasible or not, with
`∑ i, q i (1 - q i) = 1/2` is `(1/2, 1/2)`. -/
theorem uniformTwo_eq_half_of_attains {q : Fin 2 → ℝ}
    (h : ∑ i, uniformRevenueCurve (q i) = 1 / 2) : q = fun _ => 1 / 2 := by
  simp only [Fin.sum_univ_two, uniformRevenueCurve] at h
  have h0 : (q 0 - 1 / 2) ^ 2 + (q 1 - 1 / 2) ^ 2 = 0 := by nlinarith
  have e0 : q 0 = 1 / 2 := by nlinarith [sq_nonneg (q 0 - 1 / 2), sq_nonneg (q 1 - 1 / 2)]
  have e1 : q 1 = 1 / 2 := by nlinarith [sq_nonneg (q 0 - 1 / 2), sq_nonneg (q 1 - 1 / 2)]
  funext i
  fin_cases i
  · exact e0
  · exact e1

/-! ### A supremum that is not a maximum -/

/-- A curve with a downward jump at `1`: `q` for `q < 1`, and `0` for `q ≥ 1`. It is concave on
`[0, 1]` (`concaveOn_jumpCurve`). -/
noncomputable def jumpCurve (q : ℝ) : ℝ := if q < 1 then q else 0

/-- `jumpCurve` is concave on `[0, 1]`: the jump at the endpoint `1` is downward. -/
theorem concaveOn_jumpCurve : ConcaveOn ℝ (Icc 0 1) jumpCurve := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy s t hs ht hst
  simp only [smul_eq_mul, jumpCurve]
  have key : ∀ u ∈ Icc (0 : ℝ) 1, jumpCurve u ≤ u := by
    intro u hu; unfold jumpCurve; split_ifs <;> linarith [hu.1]
  have hz : s * x + t * y ≤ 1 := by nlinarith [hx.2, hy.2]
  by_cases hlt : s * x + t * y < 1
  · simp only [hlt, ↓reduceIte]
    have e1 := key x hx
    have e2 := key y hy
    unfold jumpCurve at e1 e2
    nlinarith [mul_le_mul_of_nonneg_left e1 hs, mul_le_mul_of_nonneg_left e2 ht]
  · -- the combination equals `1`, so both points with positive weight equal `1`
    have heq : s * x + t * y = 1 := le_antisymm hz (not_lt.1 hlt)
    simp only [hlt, ↓reduceIte]
    have ax : 0 ≤ s * (1 - x) := mul_nonneg hs (sub_nonneg.2 hx.2)
    have ay : 0 ≤ t * (1 - y) := mul_nonneg ht (sub_nonneg.2 hy.2)
    have hsum : s * (1 - x) + t * (1 - y) = 0 := by linear_combination hst - heq
    have hxv : s * (1 - x) = 0 := by linarith
    have hyv : t * (1 - y) = 0 := by linarith
    have cx : s * (if x < 1 then x else 0) = 0 := by
      split_ifs with h
      · rcases mul_eq_zero.1 hxv with h' | h'
        · simp [h']
        · exact absurd h (by linarith)
      · ring
    have cy : t * (if y < 1 then y else 0) = 0 := by
      split_ifs with h
      · rcases mul_eq_zero.1 hyv with h' | h'
        · simp [h']
        · exact absurd h (by linarith)
      · ring
    rw [cx, cy]; norm_num

/-- **A supremum that is not attained.** For one bidder with the curve `jumpCurve`, concave on
`[0, 1]` (`concaveOn_jumpCurve`), the ex ante revenue is `1`, but every feasible point earns
strictly less. -/
theorem exAnteRevenue_jump_not_attained :
    exAnteRevenue (fun _ : Unit => jumpCurve) = 1 ∧
      ∀ q : Unit → ℝ, IsExAnteFeasible q → ∑ i, jumpCurve (q i) < 1 := by
  have hlt : ∀ q : Unit → ℝ, IsExAnteFeasible q → ∑ i, jumpCurve (q i) < 1 := by
    intro q hq
    simp only [Finset.univ_unique, Finset.sum_singleton, jumpCurve]
    split_ifs with h
    · exact h
    · norm_num
  refine ⟨?_, hlt⟩
  refine le_antisymm (exAnteRevenue_le fun q hq => (hlt q hq).le) ?_
  have hbdd : BddAbove (exAnteValues fun _ : Unit => jumpCurve) :=
    ⟨1, by rintro _ ⟨q, hq, rfl⟩; exact (hlt q hq).le⟩
  refine le_of_forall_lt fun c hc => ?_
  -- feasible points `1 - ε` approach `1`
  have hu0 : 0 ≤ max c 0 := le_max_right _ _
  have hm : max c 0 < 1 := max_lt hc one_pos
  set x : ℝ := (max c 0 + 1) / 2
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by simp only [x]; linarith
  have hcx : c < x := by simp only [x]; linarith [le_max_left c 0]
  have hq : IsExAnteFeasible (fun _ : Unit => x) := by
    refine ⟨fun _ => hx0, ?_⟩
    simp only [Finset.univ_unique, Finset.sum_singleton]; exact hx1.le
  have := sum_le_exAnteRevenue hbdd hq
  simp only [Finset.univ_unique, Finset.sum_singleton, jumpCurve, hx1, ↓reduceIte] at this
  linarith

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
