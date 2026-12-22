/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The finite triangular grids defining Cont(γ)

Jin, Lu, Qi, Tang and Xiao, *Tight Approximation Ratio of Anonymous Pricing*,
arXiv:1811.00763, Definition 1 (§3.2 and Appendix D). We index by `n : ℕ`, with the paper's
resolution parameter `N = n + 1` (grid spacing `1/N`), and reverse the paper's order: `k = 0` is
the lowest price. The last grid cell ends at infinity, where `R(∞) = 0`.

The definitions below are total functions of real parameters. They describe triangular buyers,
probabilities and distribution functions only for `γ ≥ 1` and the grid indices
`k ≤ contGridLast n`; for a single buyer, the quantile and log formulas need a price `v > 0` and an
increment `d ≥ 0`.
-/

@[expose] public section

open Real Set Filter Topology Finset

namespace MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

/-- Last index in the increasing grid; there are `(n+1)^2` buyers. -/
def contGridLast (n : ℕ) : ℕ := n * (n + 2)

/-- The price `γ + (k + 1)/(n + 1)` at grid position `k`, in increasing order. -/
noncomputable def contGridPrice (γ : ℝ) (n k : ℕ) : ℝ := γ + ((k : ℝ) + 1) / ((n : ℝ) + 1)

/-- The increment `R(v_k) - R(v_{k+1})` at grid index `k`, with `v_k = contGridPrice γ n k`, and
`R(v_L) - 0` at the last index `L = contGridLast n`, where the top cell ends at infinity. For
`γ ≥ 1` these are the positive potential increments of Definition 1 (`contGridIncrement_pos`). -/
noncomputable def contGridIncrement (γ : ℝ) (n k : ℕ) : ℝ :=
  R (contGridPrice γ n k) - if k < contGridLast n then R (contGridPrice γ n (k + 1)) else 0

/-- The quantile `(exp d - 1) / (v + (exp d - 1))`. For `v > 0` and `d ≥ 0` it lies in `[0, 1)`
(`triangularMonopolyQuantile_mem`) and is the monopoly quantile of the triangular buyer with price
`v` and potential increment `d` (`triangularMonopolyQuantile_potential`). -/
noncomputable def triangularMonopolyQuantile (v d : ℝ) : ℝ :=
  (Real.exp d - 1) / (v + (Real.exp d - 1))

/-- The grid indices `k ≤ contGridLast n` with `x < contGridPrice γ n k`, the strict condition in
Eq. (28) of Appendix D. For `γ ≥ 1` these are the buyers whose positive virtual value exceeds `x`.
-/
noncomputable def contGridActive (γ : ℝ) (n : ℕ) (x : ℝ) : Finset ℕ :=
  (range (contGridLast n + 1)).filter fun k => x < contGridPrice γ n k

/-- The product of `1 - q_k` over the active indices `k`, where
`q_k = triangularMonopolyQuantile v_k d_k` with `v_k = contGridPrice γ n k` and
`d_k = contGridIncrement γ n k`. For `γ ≥ 1` and `x > 1` this is the distribution function at `x`
of the largest virtual value of the finite triangular instance: buyer `k` has the virtual value
`v_k` with probability `q_k`, independently of the others, and a nonpositive virtual value
otherwise. For `γ < 1` it need not be a probability. -/
noncomputable def contGridVirtualCDF (γ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∏ k ∈ contGridActive γ n x,
    (1 - triangularMonopolyQuantile (contGridPrice γ n k) (contGridIncrement γ n k))

/-- The log term `log(1 + (exp d - 1) / v)`. For `v > 0` and `d ≥ 0` it equals `-log(1 - q)` with
`q = triangularMonopolyQuantile v d` (`one_sub_triangularMonopolyQuantile_eq_exp`). -/
noncomputable def triangularLogTerm (v d : ℝ) : ℝ := Real.log (1 + (Real.exp d - 1) / v)

/-- The sum of `triangularLogTerm v_k d_k` over the active indices `k`. For `γ ≥ 1`,
`contGridVirtualCDF γ n x = exp (-contGridLog γ n x)` (`contGridVirtualCDF_eq_exp`). -/
noncomputable def contGridLog (γ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ contGridActive γ n x, triangularLogTerm (contGridPrice γ n k) (contGridIncrement γ n k)

lemma contGridLast_count (n : ℕ) : contGridLast n + 1 = (n + 1) ^ 2 := by
  unfold contGridLast
  ring

lemma contGridPrice_last (γ : ℝ) (n : ℕ) :
    contGridPrice γ n (contGridLast n) = γ + (n + 1 : ℕ) := by
  unfold contGridPrice contGridLast
  push_cast
  have hn : 0 < (n : ℝ) + 1 := by positivity
  field_simp
  ring

lemma contGridPrice_gt {γ : ℝ} (hγ : 1 ≤ γ) (n k : ℕ) : 1 < contGridPrice γ n k := by
  unfold contGridPrice
  exact hγ.trans_lt (lt_add_of_pos_right _ (by positivity))

lemma contGridPrice_succ (γ : ℝ) (n k : ℕ) :
    contGridPrice γ n (k + 1) = contGridPrice γ n k + 1 / ((n : ℝ) + 1) := by
  simp only [contGridPrice, Nat.cast_add, Nat.cast_one, add_div]
  ring

lemma contGridIncrement_pos {γ : ℝ} (hγ : 1 ≤ γ) (n k : ℕ) :
    0 < contGridIncrement γ n k := by
  unfold contGridIncrement
  split_ifs
  · apply sub_pos.mpr
    apply strictAntiOn_R (contGridPrice_gt hγ n k) (contGridPrice_gt hγ n (k + 1))
    rw [contGridPrice_succ]
    exact lt_add_of_pos_right _ (by positivity)
  · simpa using R_pos (contGridPrice_gt hγ n k)

lemma contGridIncrement_nonneg {γ : ℝ} (hγ : 1 ≤ γ) (n k : ℕ) :
    0 ≤ contGridIncrement γ n k := (contGridIncrement_pos hγ n k).le

lemma triangularMonopolyQuantile_mem {v d : ℝ} (hv : 0 < v) (hd : 0 ≤ d) :
    triangularMonopolyQuantile v d ∈ Set.Ico (0 : ℝ) 1 := by
  have h : 0 ≤ Real.exp d - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hd)
  have ht : 0 < v + (Real.exp d - 1) := add_pos_of_pos_of_nonneg hv h
  exact ⟨div_nonneg h ht.le, (div_lt_one ht).mpr (lt_add_of_pos_left _ hv)⟩

lemma one_sub_triangularMonopolyQuantile_eq_exp {v d : ℝ} (hv : 0 < v) (hd : 0 ≤ d) :
    1 - triangularMonopolyQuantile v d = Real.exp (-triangularLogTerm v d) := by
  have h : 0 ≤ Real.exp d - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hd)
  have ht : 0 < v + (Real.exp d - 1) := add_pos_of_pos_of_nonneg hv h
  have hz : 0 < 1 + (Real.exp d - 1) / v := add_pos_of_pos_of_nonneg one_pos (div_nonneg h hv.le)
  rw [triangularLogTerm, Real.exp_neg, Real.exp_log hz, triangularMonopolyQuantile]
  field_simp
  ring

/-- For `γ ≥ 1` and every real `x`, `contGridVirtualCDF γ n x = exp (-contGridLog γ n x)`. The
identity holds for all `x`; the product is a distribution function of virtual values on `x > 1`.
-/
theorem contGridVirtualCDF_eq_exp {γ : ℝ} (hγ : 1 ≤ γ) (n : ℕ) (x : ℝ) :
    contGridVirtualCDF γ n x = Real.exp (-contGridLog γ n x) := by
  unfold contGridVirtualCDF contGridLog
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_congr rfl fun k _ => one_sub_triangularMonopolyQuantile_eq_exp
    (zero_lt_one.trans (contGridPrice_gt hγ n k)) (contGridIncrement_nonneg hγ n k)

/-- The first grid index whose price exceeds `max x γ` (`contGridStart_lower`). It is not clamped
to the last index `contGridLast n`, so it may lie above the grid. -/
noncomputable def contGridStart (γ : ℝ) (n : ℕ) (x : ℝ) : ℕ :=
  ⌊((n : ℝ) + 1) * max (x - γ) 0⌋₊

lemma contGridStart_lower (γ : ℝ) (n : ℕ) (x : ℝ) :
    max x γ < contGridPrice γ n (contGridStart γ n x) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have h := Nat.lt_floor_add_one (((n : ℝ) + 1) * max (x - γ) 0)
  change _ < (contGridStart γ n x : ℝ) + 1 at h
  have he : max x γ = γ + max (x - γ) 0 := by
    rcases le_total x γ with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
  rw [he, contGridPrice, add_lt_add_iff_left, lt_div_iff₀ hn, mul_comm]
  exact h

lemma contGridStart_upper (γ : ℝ) (n : ℕ) (x : ℝ) :
    contGridPrice γ n (contGridStart γ n x) ≤ max x γ + 1 / ((n : ℝ) + 1) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have h := Nat.floor_le (show 0 ≤ ((n : ℝ) + 1) * max (x - γ) 0 by positivity)
  change (contGridStart γ n x : ℝ) ≤ _ at h
  have he : max x γ = γ + max (x - γ) 0 := by
    rcases le_total x γ with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
  rw [he, contGridPrice, add_assoc, add_le_add_iff_left, div_le_iff₀ hn]
  field_simp
  nlinarith

lemma contGridActive_eq_Ico (γ : ℝ) (n : ℕ) (x : ℝ) :
    contGridActive γ n x = Finset.Ico (contGridStart γ n x) (contGridLast n + 1) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  ext k
  simp only [contGridActive, mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hbound, h⟩
    refine ⟨?_, hbound⟩
    by_contra! hk
    have hcast : (k : ℝ) + 1 ≤ (contGridStart γ n x : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hk
    have hfloor := Nat.floor_le (show 0 ≤ ((n : ℝ) + 1) * max (x - γ) 0 by positivity)
    change (contGridStart γ n x : ℝ) ≤ _ at hfloor
    have hpos : 0 < (k : ℝ) + 1 := by positivity
    have hx : γ ≤ x := by
      by_contra! hl
      rw [max_eq_right (sub_nonpos.mpr hl.le), mul_zero] at hfloor
      linarith
    rw [max_eq_left (sub_nonneg.mpr hx)] at hfloor
    unfold contGridPrice at h
    have hh : (x - γ) * ((n : ℝ) + 1) < (k : ℝ) + 1 :=
      (lt_div_iff₀ hn).mp (by linarith)
    nlinarith [hcast.trans hfloor]
  · rintro ⟨h, hbound⟩
    refine ⟨hbound, ?_⟩
    have hv : contGridPrice γ n (contGridStart γ n x) ≤ contGridPrice γ n k := by
      unfold contGridPrice
      gcongr
    exact (le_max_left x γ).trans_lt ((contGridStart_lower γ n x).trans_le hv)

/-- For `a ≤ b`, `∑_{k ∈ [a, b)} (f k - f (k + 1)) = f a - f b`, the reverse of
`Finset.sum_Ico_sub`. -/
lemma sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  have hs : ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := Finset.sum_Ico_sub f h
  rw [← neg_sub (f b) (f a), ← hs, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => (neg_sub _ _).symm

/-- For `a ≤ L = contGridLast n`, the increments at the indices `a, …, L`, including the last one
`R(v_L) - 0`, sum to `R(v_a)`: Definition 1's potential budget telescopes. The bound on `a` is
needed: for `a > L` the sum is empty, while `R(v_a) > 0` when `γ ≥ 1`. -/
theorem sum_contGridIncrement_Ico (γ : ℝ) (n a : ℕ) (ha : a ≤ contGridLast n) :
    ∑ k ∈ Finset.Ico a (contGridLast n + 1), contGridIncrement γ n k = R (contGridPrice γ n a) := by
  rw [Finset.sum_Ico_succ_top ha]
  have he : (∑ k ∈ Finset.Ico a (contGridLast n), contGridIncrement γ n k) =
      R (contGridPrice γ n a) - R (contGridPrice γ n (contGridLast n)) := by
    rw [← sum_Ico_sub_succ (fun k => R (contGridPrice γ n k)) ha]
    exact Finset.sum_congr rfl fun k hk => by
      rw [contGridIncrement, ite_eq_left (Finset.mem_Ico.mp hk).2]
  rw [he, contGridIncrement, ite_eq_right (lt_irrefl _), sub_zero, sub_add_cancel]

/-- For `v > 0` and `d ≥ 0`, with `q = triangularMonopolyQuantile v d`,
`log(1 + v q / (1 - q)) = d`: the potential of the triangular buyer at its monopoly price is its
increment `d`. -/
lemma triangularMonopolyQuantile_potential {v d : ℝ} (hv : 0 < v) (hd : 0 ≤ d) :
    Real.log (1 + v * triangularMonopolyQuantile v d /
      (1 - triangularMonopolyQuantile v d)) = d := by
  let a := Real.exp d - 1
  have ha : 0 ≤ a := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hd)
  have ht : 0 < v + a := add_pos_of_pos_of_nonneg hv ha
  change Real.log (1 + v * (a / (v + a)) / (1 - a / (v + a))) = d
  have he : 1 - a / (v + a) = v / (v + a) := by
    field_simp
    ring
  rw [he]
  have he' : v * (a / (v + a)) / (v / (v + a)) = a := by
    field_simp
  rw [he']
  have hs : 1 + a = Real.exp d := by dsimp [a]; ring
  rw [hs, Real.log_exp]

/-- For `γ ≥ 1` and `a ≤ L = contGridLast n`, the sum over `k = a, …, L` of
`log(1 + v_k q_k / (1 - q_k))` equals `R(v_a)`, where `v_k` is the grid price and `q_k` its
monopoly quantile. This is the prefix potential constraint of Definition 1 in increasing-grid
coordinates. -/
theorem sum_triangularMonopolyQuantile_potential_eq_R {γ : ℝ} (hγ : 1 ≤ γ)
    (n a : ℕ) (ha : a ≤ contGridLast n) :
    ∑ k ∈ Finset.Ico a (contGridLast n + 1),
      Real.log (1 + contGridPrice γ n k *
        triangularMonopolyQuantile (contGridPrice γ n k) (contGridIncrement γ n k) /
        (1 - triangularMonopolyQuantile (contGridPrice γ n k) (contGridIncrement γ n k))) =
      R (contGridPrice γ n a) := by
  simp_rw [triangularMonopolyQuantile_potential
    (zero_lt_one.trans (contGridPrice_gt hγ n _)) (contGridIncrement_nonneg hγ n _)]
  exact sum_contGridIncrement_Ico γ n a ha

end MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
