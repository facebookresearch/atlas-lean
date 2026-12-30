/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.AlternatingValence.RadialTail
public import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic

/-!
# A meromorphic product with alternating divisors

A point is close to at most one of the disks. After omitting that factor the product
converges locally uniformly and stays close to one, even on a ball large enough to
estimate its derivative by Schwarz's lemma.
-/

noncomputable section
namespace AlternatingValence

open Filter Topology Set Metric Finset

/-- For the normalized power `P` of degree `degree j`, use `P / (P - 1)` at even `j`
and `(P - 1) / P` at odd `j`, with division by zero as in `ℂ`. -/
@[expose] public def piece (j : ℕ) (z : ℂ) : ℂ :=
  let p := power j (degree j) z
  if j % 2 = 0 then p / (p - 1) else (p - 1) / p

/-- Infinite product of the alternating rational factors. -/
@[expose] public def spiral (z : ℂ) := ∏' j, piece j z

/-- The product `F` rotated by `w ↦ (w - 1) / (w + 1)`, evaluated using division in `ℂ`. -/
@[expose] public def witness (z : ℂ) := (spiral z - 1) / (spiral z + 1)

private def allowance (j : ℕ) : ℝ := (1 / 10 ^ 12) * (100 / 101) ^ j

private lemma allowance_sum : Summable allowance ∧ ∑' j, allowance j ≤ 1 / 10 ^ 8 := by
  unfold allowance
  constructor
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

variable {j k : ℕ} {z w : ℂ}

private lemma far_power (h : 10001 / 10000 < ‖coord k w‖) :
    1 + 10 ^ 12 * (101 / 100 : ℝ) ^ k ≤ ‖power k (degree k) w‖ := by
  rw [power, norm_pow]
  have h₁ := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 10000 by norm_num) (degree k)
  have h₂ := h₁.trans (pow_le_pow_left₀ (by norm_num) (by linarith : 1 + 1 / 10000 ≤ ‖coord k w‖)
    (degree k))
  linarith [degree_lower k, show 0 < (101 / 100 : ℝ) ^ k by positivity]

private lemma far_estimate (h : 10001 / 10000 < ‖coord k w‖) :
    DifferentiableAt ℂ (piece k) w ∧ ‖piece k w - 1‖ ≤ allowance k := by
  let p := power k (degree k)
  have h₁ : 1 + 10 ^ 12 * (101 / 100 : ℝ) ^ k ≤ ‖p w‖ := far_power h
  have h₂ : 10 ^ 12 * (101 / 100 : ℝ) ^ k ≤ ‖p w - 1‖ := by
    have h₀ := norm_sub_norm_le (p w) 1
    rw [norm_one] at h₀
    linarith
  have hp : 0 < 10 ^ 12 * (101 / 100 : ℝ) ^ k := by positivity
  have hn := norm_pos_iff.mp (lt_of_lt_of_le hp h₂)
  have hn' := norm_pos_iff.mp (show 0 < ‖p w‖ by linarith)
  have hd : DifferentiableAt ℂ p w := (power_analytic _ _ _).differentiableAt
  have he : allowance k = 1 / (10 ^ 12 * (101 / 100 : ℝ) ^ k) := by
    rw [allowance, one_div, one_div, mul_inv, ← inv_pow (101 / 100 : ℝ), inv_div]
  by_cases hb : k % 2 = 0
  · have hf : piece k = fun u => p u / (p u - 1) := by ext1; simp [piece, hb, p]
    rw [hf, he]
    refine ⟨hd.div (hd.sub_const _) hn, ?_⟩
    rw [div_sub_one hn, sub_sub_cancel, norm_div, norm_one]
    exact one_div_le_one_div_of_le hp h₂
  · have hf : piece k = fun u => (p u - 1) / p u := by ext1; simp [piece, hb, p]
    rw [hf, he]
    refine ⟨(hd.sub_const _).div hd hn', ?_⟩
    rw [div_sub_one hn', sub_right_comm, sub_self, zero_sub, norm_div, norm_neg, norm_one]
    exact one_div_le_one_div_of_le hp (by linarith)

private lemma close_product {a : ℕ → ℂ} {u : ℂ} (h : HasProd (fun k => 1 + a k) u)
    (ha : ∀ k, ‖a k‖ ≤ allowance k) : ‖u - 1‖ ≤ 1 / 10 ^ 7 := by
  have ht := (h.tendsto_prod_nat.sub_const 1).norm
  apply le_of_tendsto ht
  refine Eventually.of_forall fun n => (norm_prod_one_add_sub_one_le (range n) a).trans ?_
  have hs : ∑ k ∈ range n, ‖a k‖ ≤ 1 / 10 ^ 8 := by
    refine (sum_le_sum fun k _ => ha k).trans ?_
    exact (allowance_sum.1.sum_le_tsum _ (fun k _ => by unfold allowance; positivity)).trans
      allowance_sum.2
  have he := (Real.exp_le_exp.mpr hs).trans
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  linarith

/-- If every enlarged disk except possibly `j` misses `z`, the product locally splits
as that factor times an analytic function within `10⁻⁷` of one at `z`. The latter's
derivative at `z` is bounded by `10000 / (1 + ‖z‖)`. -/
public lemma split_spiral (h : ∀ k ≠ j, ¬near k z) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ ‖g z - 1‖ ≤ 1 / 10 ^ 7 ∧
      ‖deriv g z‖ ≤ 10000 / (1 + ‖z‖) ∧ spiral =ᶠ[𝓝 z] g * piece j := by
  let d := (1 + ‖z‖) / 10000
  let U := ball z d
  let a (k : ℕ) (w : ℂ) := if k = j then 0 else piece k w - 1
  let g (w : ℂ) := ∏' k, (1 + a k w)
  have hd : 0 < d := by unfold d; positivity
  have hz : z ∈ U := mem_ball_self hd
  have hf (k : ℕ) (w : ℂ) (hw : w ∈ U) :
      DifferentiableAt ℂ (a k) w ∧ ‖a k w‖ ≤ allowance k := by
    by_cases hk : k = j
    · simp only [a, hk, ↓reduceIte, norm_zero]
      exact ⟨differentiableAt_const _, by unfold allowance; positivity⟩
    obtain ⟨h₁, h₂⟩ := far_estimate (far_ball (h k hk) hw)
    simpa only [a, hk, ↓reduceIte] using And.intro (h₁.sub_const 1) h₂
  have hd' (k : ℕ) : DifferentiableOn ℂ (a k) U := fun w hw =>
    (hf k w hw).1.differentiableWithinAt
  have hu : HasProdLocallyUniformlyOn (fun k w => 1 + a k w) g U :=
    (Summable.multipliableLocallyUniformlyOn_nat_one_add (f := a) isOpen_ball allowance_sum.1
      (Eventually.of_forall fun k w hw => (hf k w hw).2)
      (fun k => (hd' k).continuousOn)).hasProdLocallyUniformlyOn
  have hg : DifferentiableOn ℂ g U :=
    hu.tendstoLocallyUniformlyOn_finsetRange.differentiableOn (Eventually.of_forall fun _ =>
      DifferentiableOn.fun_finsetProd fun k _ => (hd' k).const_add 1) isOpen_ball
  have hc (w : ℂ) (hw : w ∈ U) : ‖g w - 1‖ ≤ 1 / 10 ^ 7 :=
    close_product (a := fun k => a k w) (hu.hasProd hw) (fun k => (hf k w hw).2)
  have hm : MapsTo g U (closedBall (g z) 1) := by
    intro w hw
    rw [mem_closedBall]
    have ht := dist_triangle (g w) 1 (g z)
    rw [dist_comm 1, dist_eq_norm (g w) 1, dist_eq_norm (g z) 1] at ht
    linarith [hc w hw, hc z hz]
  refine ⟨g, hg.analyticAt (ball_mem_nhds _ hd), hc z hz, ?_, ?_⟩
  · have he := Complex.norm_deriv_le_div_of_mapsTo_ball hg hm hd
    exact he.trans_eq (by unfold d; rw [div_div_eq_mul_div, one_mul])
  filter_upwards [ball_mem_nhds z hd] with w hw
  have hh := (hu.hasProd hw).mul (hasProd_ite_eq j (piece j w))
  have he : (fun k => (1 + a k w) * (if k = j then piece j w else 1)) = fun k => piece k w := by
    funext k
    by_cases hk : k = j <;> simp [a, hk]
  rw [he] at hh
  exact hh.tprod_eq

private lemma piece_meromorphic (j : ℕ) (z : ℂ) : MeromorphicAt (piece j) z := by
  have h := (power_analytic j (degree j) z).meromorphicAt
  have h' := h.sub (MeromorphicAt.const (1 : ℂ) z)
  unfold piece
  by_cases hj : j % 2 = 0 <;> simp only [hj, ↓reduceIte]
  · exact h.div h'
  exact h'.div h

/-- The full product is meromorphic on the plane. -/
public lemma spiral_meromorphic (z : ℂ) : MeromorphicAt spiral z := by
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt ‖z‖ (by norm_num : (1 : ℝ) < 3 / 2)
  obtain ⟨j, _, hj⟩ := select_index (i := i) (hi.trans_le (radius_mono (Nat.le_succ i)))
  obtain ⟨g, hg, _, _, he⟩ := split_spiral hj
  exact (hg.meromorphicAt.mul (piece_meromorphic _ _)).congr
    (he.symm.filter_mono nhdsWithin_le_nhds)

/-- The rotated product is meromorphic on the entire plane. -/
public lemma witness_meromorphic : MeromorphicOn witness univ := by
  intro z _
  have h := spiral_meromorphic z
  have ho := MeromorphicAt.const (1 : ℂ) z
  exact (h.sub ho).div (h.add ho)

end AlternatingValence
