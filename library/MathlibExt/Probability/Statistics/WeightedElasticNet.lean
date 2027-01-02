/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.ElasticNet
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.Compact

/-!
# Weighted elastic net for centered regression

Only the absolute-value penalty carries coordinate weights. A positive ridge term controls
all directions, even with no observations or with linearly dependent columns.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.ElasticNet

open Finset Set Matrix

noncomputable section

/-- For a finite real design `X`, response `z`, real parameters `l₁, l₂` and real feature
weights `w`, the centered weighted elastic-net loss at `b` is half the residual sum of squares
plus `l₁ ∑ k, w k |b k| + (l₂ / 2) ∑ k, (b k)²`. There is no intercept or sample-size divisor.
The formula is defined for arbitrary weights; its statistical use has positive weights.

Sources: Shimamura et al., *Recursive regularization for inferring gene networks from time-course
gene expression profiles*, Methods, Eq. (6), <https://doi.org/10.1186/1752-0509-3-41>. -/
def weightedObjective {τ ι : Type*} [Fintype τ] [Fintype ι]
    (X : Matrix τ ι ℝ) (z : τ → ℝ) (l₁ l₂ : ℝ) (w b : ι → ℝ) : ℝ :=
  (∑ t, (z t - X t ⬝ᵥ b) ^ 2) / 2 + l₁ * ∑ k, w k * |b k| + (l₂ / 2) * ∑ k, b k ^ 2

/-- On a finite design with `N > 0` rows, for real `c, α`, arbitrary response and slopes, the
unit-weight loss with parameters `Ncα` and `Nc(1−α)` is `N` times the Gaussian elastic-net
objective at intercept zero, overall penalty `c` and mixing parameter `α`.

Sources: Shimamura et al., Eqs. (3), (6), <https://doi.org/10.1186/1752-0509-3-41>;
Friedman, Hastie and Tibshirani, Eqs. (1)–(2), <https://doi.org/10.18637/jss.v033.i01>.
The conversion of normalizations is derived here. -/
theorem weightedObjective_one {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (X : Matrix (Fin N) ι ℝ) (z : Fin N → ℝ)
    (c α : ℝ) (b : ι → ℝ) :
    weightedObjective X z (N * c * α) (N * c * (1 - α)) 1 b =
      N * elasticNetObjective X z c α (0, b) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [weightedObjective, Pi.one_apply, one_mul, elasticNetObjective, elasticNetPenalty,
    linearScore, zero_add]
  field_simp
  ring

private theorem sq_mix {s t : ℝ} (h : s + t = 1) (x y : ℝ) :
    s * x ^ 2 + t * y ^ 2 - (s * x + t * y) ^ 2 = s * t * (x - y) ^ 2 := by
  rw [show t = 1 - s by linarith]; ring

/-- For a finite real design and response, nonnegative absolute-value penalty `l₁`, nonnegative
coordinate weights, and strictly positive ridge parameter `l₂`, the centered weighted objective
is strictly convex in its slopes on the entire coefficient space, without a rank assumption.

Sources: Shimamura et al., Methods, Eq. (6) and Grouping Effect,
<https://doi.org/10.1186/1752-0509-3-41>.
Strict convexity for nonnegative weights is derived here. -/
theorem strictConvexOn_weightedObjective {τ ι : Type*} [Fintype τ] [Fintype ι]
    (X : Matrix τ ι ℝ) (z : τ → ℝ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 < l₂) {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) :
    StrictConvexOn ℝ univ (weightedObjective X z l₁ l₂ w) := by
  refine ⟨convex_univ, fun x _ y _ hxy s t hs ht hst => ?_⟩
  let R (b : ι → ℝ) (i : τ) := z i - X i ⬝ᵥ b
  have mix (i : τ) : R (s • x + t • y) i = s * R x i + t * R y i := by
    dsimp [R]; rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]; linear_combination -(z i) * hst
  have hR := sum_le_sum (s := (Finset.univ : Finset τ)) fun i _ => show
      R (s • x + t • y) i ^ 2 ≤ s * (R x i) ^ 2 + t * (R y i) ^ 2 from by
        rw [mix, ← sub_nonneg, sq_mix hst]; positivity
  have hA := sum_le_sum (s := (Finset.univ : Finset ι)) fun k _ => show
      w k * |s * x k + t * y k| ≤ s * (w k * |x k|) + t * (w k * |y k|) from by
        have h := mul_le_mul_of_nonneg_left (abs_add_le (s * x k) (t * y k)) (hw k)
        rw [abs_mul, abs_mul, abs_of_nonneg hs.le, abs_of_nonneg ht.le] at h
        linarith only [h]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hxy
  have hQ := sum_lt_sum (s := (Finset.univ : Finset ι))
    (fun j _ => show (s * x j + t * y j) ^ 2 ≤ s * x j ^ 2 + t * y j ^ 2 from by
      rw [← sub_nonneg, sq_mix hst]; positivity)
    ⟨k, mem_univ k, by
      rw [← sub_pos, sq_mix hst]
      exact mul_pos (mul_pos hs ht) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))⟩
  simp only [sum_add_distrib, ← mul_sum] at hR hA hQ
  change (∑ i, R (s • x + t • y) i ^ 2) / 2 + l₁ * ∑ j, w j * |s * x j + t * y j| +
      l₂ / 2 * ∑ j, (s * x j + t * y j) ^ 2 <
    s * weightedObjective X z l₁ l₂ w x + t * weightedObjective X z l₁ l₂ w y
  dsimp [R] at hR ⊢
  unfold weightedObjective
  linarith only [hR, mul_le_mul_of_nonneg_left hA h₁, mul_lt_mul_of_pos_left hQ h₂]

/-- With a finite real design and response, nonnegative `l₁` and weights, and positive `l₂`,
there is exactly one global minimizer of the centered weighted elastic-net objective.
Neither a full-rank design nor a nonempty sample is required.

Sources: Shimamura et al., Methods, Eqs. (6)–(7), <https://doi.org/10.1186/1752-0509-3-41>.
Existence and uniqueness in this generality are derived here. -/
theorem existsUnique_isMinOn_weightedObjective {τ ι : Type*} [Fintype τ] [Fintype ι]
    (X : Matrix τ ι ℝ) (z : τ → ℝ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 < l₂) {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) :
    ∃! b, IsMinOn (weightedObjective X z l₁ l₂ w) univ b := by
  let F := weightedObjective X z l₁ l₂ w
  let M := Real.sqrt (2 * F 0 / l₂)
  let K := Set.univ.pi (fun _ : ι => Icc (-M) M)
  have bound {b : ι → ℝ} (hb : F b ≤ F 0) : b ∈ K := by
    refine Set.mem_univ_pi.mpr fun k => ?_
    have hs := single_le_sum (f := fun j => b j ^ 2) (fun j _ => sq_nonneg _) (mem_univ k)
    have hpen := mul_nonneg h₁ (sum_nonneg (s := Finset.univ) fun j _ =>
      mul_nonneg (hw j) (abs_nonneg (b j)))
    have hr := sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (z i - X i ⬝ᵥ b)
    have hsq : b k ^ 2 ≤ 2 * F 0 / l₂ := by
      apply (le_div_iff₀ h₂).mpr
      change weightedObjective X z l₁ l₂ w b ≤ F 0 at hb
      unfold weightedObjective at hb
      linarith only [hb, hpen, hr, mul_le_mul_of_nonneg_left hs h₂.le]
    exact abs_le.mp <| (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hc : Continuous F := by unfold F weightedObjective dotProduct; fun_prop
  obtain ⟨b, _, hb⟩ := (isCompact_univ_pi (fun _ => isCompact_Icc) : IsCompact K).exists_isMinOn
    ⟨0, bound le_rfl⟩ hc.continuousOn
  have hg : IsMinOn F univ b := isMinOn_univ_iff.mpr fun b' => by
    rcases le_total (F b') (F 0) with h | h
    · exact hb (bound h)
    · exact (hb (bound le_rfl)).trans h
  exact ⟨b, hg, fun b' hb' => (strictConvexOn_weightedObjective X z h₁ h₂ hw).eq_of_isMinOn
    hb' hg trivial trivial⟩

/-- Replacing a single coordinate changes a separable sum by the difference of its two terms. -/
private theorem sum_change {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℝ → ℝ) (b : ι → ℝ) (k : ι) (v : ℝ) :
    ∑ i, g i (Function.update b k v i) = (∑ i, g i (b i)) - g k (b k) + g k v := by
  have h := sum_erase_add (Finset.univ : Finset ι) (fun i => g i (b i)) (mem_univ k)
  rw [← sum_erase_add (Finset.univ : Finset ι) (fun i => g i (Function.update b k v i))
    (mem_univ k), Function.update_self]
  have he : ∑ i ∈ Finset.univ.erase k, g i (Function.update b k v i) =
      ∑ i ∈ Finset.univ.erase k, g i (b i) := sum_congr rfl fun i hi => by
    rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [he]; linarith

/-- At any global minimizer `b` of the finite weighted objective with positive ridge `l₂`,
coordinate `k` vanishes if its absolute column score against the residual with coordinate `k`
removed is at most `l₁ wₖ`. The score depends only on the other fitted coefficients. This
sufficient screening criterion needs no column normalization or independence.

Sources: derived here from Shimamura et al., Methods, Eq. (6),
<https://doi.org/10.1186/1752-0509-3-41>. -/
theorem eq_zero_of_partial_score_le {τ ι : Type*} [Fintype τ] [Fintype ι]
    (X : Matrix τ ι ℝ) (z : τ → ℝ) {l₁ l₂ : ℝ} (h₂ : 0 < l₂)
    {w b : ι → ℝ} (hb : IsMinOn (weightedObjective X z l₁ l₂ w) univ b) (k : ι)
    (h : |∑ t, X t k * (z t - X t ⬝ᵥ b + X t k * b k)| ≤ l₁ * w k) : b k = 0 := by
  classical
  let u := Function.update b k 0
  let r (t : τ) := z t - X t ⬝ᵥ b
  let score := ∑ t, X t k * (r t + X t k * b k)
  have hu (t : τ) : z t - X t ⬝ᵥ u = r t + X t k * b k := by
    change z t - ∑ i, X t i * Function.update b k 0 i = _
    rw [sum_change (fun i x => X t i * x)]; dsimp [r, dotProduct]; ring
  have hrs : ∑ t, (z t - X t ⬝ᵥ u) ^ 2 =
      (∑ t, (r t) ^ 2) + 2 * b k * score - b k ^ 2 * ∑ t, X t k ^ 2 := by
    simp only [hu, score, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by ring
  have hp := isMinOn_univ_iff.mp hb u
  unfold weightedObjective at hp
  rw [hrs, show (∑ j, w j * |u j|) = (∑ j, w j * |b j|) - w k * |b k| by
    simpa [u] using sum_change (fun i x => w i * |x|) b k 0,
    show (∑ j, u j ^ 2) = (∑ j, b j ^ 2) - b k ^ 2 by
      calc
        _ = (∑ j, b j ^ 2) - b k ^ 2 + (0 : ℝ) ^ 2 :=
          sum_change (fun _ (x : ℝ) => x ^ (2 : ℕ)) b k 0
        _ = _ := by norm_num] at hp
  change |score| ≤ l₁ * w k at h
  have hs : b k * score ≤ |b k| * (l₁ * w k) := (le_abs_self _).trans <| by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  by_contra hn
  have hpos := mul_pos h₂ (sq_pos_of_ne_zero hn)
  have hnneg := mul_nonneg (sq_nonneg (b k)) (sum_nonneg (s := Finset.univ) fun t _ =>
    sq_nonneg (X t k))
  change (∑ t, r t ^ 2) / 2 + _ + _ ≤ _ at hp
  linarith only [hp, hs, hpos, hnneg]

end

end MathlibExt.Probability.Statistics.ElasticNet
