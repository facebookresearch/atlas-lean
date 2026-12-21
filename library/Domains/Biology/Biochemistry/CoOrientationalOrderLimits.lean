/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biochemistry.CoOrientationalOrder

/-!
# Reference values for co-orientational order

The product of the two orientational order parameters describes independent orientations.
The ratio of the smaller to the larger describes independent rotation noise on an ordered
family. Neither value is a universal bound, even for two sites.
-/

open Real
open scoped BigOperators

namespace Domains.Biology.Biochemistry.CoOrientationalOrder

variable {n : ℕ} [NeZero n]

-- The length of the mean doubled-angle vector factors without choosing directors.
private theorem order_sub_of_independent (α β : Fin n → ℝ)
    (h : ∀ f g : ℝ → ℝ, Function.Periodic f π → Function.Periodic g π →
      (𝔼 i, f (α i) * g (β i)) = (𝔼 i, f (α i)) * (𝔼 i, g (β i))) :
    orientationalOrderParameter (fun i ↦ α i - β i) =
        orientationalOrderParameter α * orientationalOrderParameter β ∧
      (𝔼 i, cos (2 * (α i - β i))) =
        (𝔼 i, cos (2 * α i)) * (𝔼 i, cos (2 * β i)) +
        (𝔼 i, sin (2 * α i)) * (𝔼 i, sin (2 * β i)) := by
  have hc : Function.Periodic (fun x ↦ cos (2 * x)) π := fun x ↦ by
    simp only [mul_add, cos_add_two_pi]
  have hs : Function.Periodic (fun x ↦ sin (2 * x)) π := fun x ↦ by
    simp only [mul_add, sin_add_two_pi]
  have hcos : (𝔼 i, cos (2 * (α i - β i))) =
      (𝔼 i, cos (2 * α i)) * (𝔼 i, cos (2 * β i)) +
      (𝔼 i, sin (2 * α i)) * (𝔼 i, sin (2 * β i)) := by
    simp_rw [mul_sub, cos_sub, Finset.expect_add_distrib, h _ _ hc hc, h _ _ hs hs]
  have hsin : (𝔼 i, sin (2 * (α i - β i))) =
      (𝔼 i, sin (2 * α i)) * (𝔼 i, cos (2 * β i)) -
      (𝔼 i, cos (2 * α i)) * (𝔼 i, sin (2 * β i)) := by
    simp_rw [mul_sub, sin_sub, Finset.expect_sub_distrib, h _ _ hs hc, h _ _ hc hs]
  refine ⟨?_, hcos⟩
  simp only [orientationalOrderParameter_eq_sqrt, hcos, hsin]
  rw [← sqrt_mul (by positivity)]
  congr 1
  ring

private theorem order_pair (x y : ℝ) :
    orientationalOrderParameter ![x, y] = |cos (x - y)| := by
  rw [orientationalOrderParameter_eq_sqrt, sq_add_sq_expect_cos_sin, ← sqrt_sq_eq_abs]
  congr 1
  have hsin : sin (y - x) = -sin (x - y) := by rw [← neg_sub x y, sin_neg]
  simp [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two, cos_sq', hsin]
  ring

private theorem coOrder_pair (x y u v : ℝ) :
    coOrientationalOrderParameter ![x, y] ![u, v] = |cos ((u - x) - (v - y))| := by
  rw [coOrientationalOrderParameter_eq, ← order_pair]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **Reference limits of the co-orientational order parameter.** For two families of
planar fiber angles $\alpha, \beta$ on $n \ge 1$ sites, averages are uniform over sites.
Independence of orientations means factorization of mixed averages for all real-valued
$\pi$-periodic functions of the two angles.

* For independent orientations with both directors along the first axis (mean doubled-angle
  cosines equal to the respective orders and mean sines zero), co-order equals the average
  of $2(p_i \cdot q_i)^2 - 1$ for the unit pseudo-vectors $p_i, q_i$, the product of the
  averages of $2p_{i,x}^2-1$ and $2q_{i,x}^2-1$, and the product of the two orders.
* If $\alpha$ has positive order and the rotation noise $\alpha - \beta$ is independent of
  $\alpha$, the order of $\beta$ is at most that of $\alpha$, and co-order is the smaller
  order divided by the larger.
* In the two-site examples derived here, the angles are $\pm\pi/12$ and $\pm\pi/6$. Opposite
  ordering gives co-order below the product, and decreasing order in both families gives
  co-order above the ratio.

Source: [N. K. Drew et al., *Metrics for assessing cytoskeletal orientational correlations
and consistency* (Theorems 4–7)][Drew2015Metrics] (not read; unverified). -/
public theorem coOrientationalOrderParameter_reference_limits (α β : Fin n → ℝ) :
    let independent := fun a b : Fin n → ℝ ↦
      ∀ f g : ℝ → ℝ, Function.Periodic f π → Function.Periodic g π →
        (𝔼 i, f (a i) * g (b i)) = (𝔼 i, f (a i)) * (𝔼 i, g (b i))
    (independent α β →
      (𝔼 i, cos (2 * α i)) = orientationalOrderParameter α → (𝔼 i, sin (2 * α i)) = 0 →
      (𝔼 i, cos (2 * β i)) = orientationalOrderParameter β → (𝔼 i, sin (2 * β i)) = 0 →
      coOrientationalOrderParameter α β =
          (𝔼 i, (2 * (pseudoVector (α i) ⬝ᵥ pseudoVector (β i)) ^ 2 - 1)) ∧
        coOrientationalOrderParameter α β =
          (𝔼 i, (2 * pseudoVector (α i) 0 ^ 2 - 1)) *
          (𝔼 i, (2 * pseudoVector (β i) 0 ^ 2 - 1)) ∧
        coOrientationalOrderParameter α β =
          orientationalOrderParameter α * orientationalOrderParameter β) ∧
    (0 < orientationalOrderParameter α → independent α (fun i ↦ α i - β i) →
      orientationalOrderParameter β ≤ orientationalOrderParameter α ∧
        coOrientationalOrderParameter α β =
          min (orientationalOrderParameter α) (orientationalOrderParameter β) /
          max (orientationalOrderParameter α) (orientationalOrderParameter β)) ∧
    (let p := ![π / 12, -(π / 12)]
     let q := ![π / 6, -(π / 6)]
     let r := ![-(π / 6), π / 6]
     coOrientationalOrderParameter p r <
         orientationalOrderParameter p * orientationalOrderParameter r ∧
       coOrientationalOrderParameter p q >
         min (orientationalOrderParameter p) (orientationalOrderParameter q) /
         max (orientationalOrderParameter p) (orientationalOrderParameter q)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hind hα sα hβ sβ
    obtain ⟨hprod, hcos⟩ := order_sub_of_independent α β hind
    rw [← coOrientationalOrderParameter_comm, coOrientationalOrderParameter_eq, hprod]
    rw [hα, sα, hβ, sβ, zero_mul, add_zero] at hcos
    refine ⟨?_, ?_, rfl⟩
    · simpa only [cos_two_mul, cos_sub, pseudoVector, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one] using hcos.symm
    · simp only [pseudoVector, Matrix.cons_val_zero, ← cos_two_mul, hα, hβ]
  · intro hpos hind
    have hprod := (order_sub_of_independent α (fun i ↦ α i - β i) hind).1
    simp only [sub_sub_cancel] at hprod
    rw [← coOrientationalOrderParameter_eq, coOrientationalOrderParameter_comm] at hprod
    have hle : orientationalOrderParameter β ≤ orientationalOrderParameter α := by
      rw [hprod]
      exact mul_le_of_le_one_right hpos.le (coOrientationalOrderParameter_mem_Icc α β).2
    refine ⟨hle, ?_⟩
    rw [min_eq_right hle, max_eq_left hle, hprod, mul_div_cancel_left₀ _ hpos.ne']
  · dsimp only
    rw [coOrder_pair, coOrder_pair, order_pair, order_pair, order_pair,
      show -(π / 6) - π / 12 - (π / 6 - -(π / 12)) = -(π / 2) by ring,
      show π / 6 - π / 12 - (-(π / 6) - -(π / 12)) = π / 6 by ring,
      show π / 12 - -(π / 12) = π / 6 by ring,
      show -(π / 6) - π / 6 = -(π / 3) by ring, show π / 6 - -(π / 6) = π / 3 by ring,
      cos_neg, cos_neg, cos_pi_div_two, cos_pi_div_three, cos_pi_div_six, abs_zero,
      abs_of_pos (by positivity : 0 < √3 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hle : 1 / 2 ≤ √3 / 2 := by gcongr; exact one_le_sqrt.mpr (by norm_num)
    rw [min_eq_right hle, max_eq_left hle, gt_iff_lt, div_lt_iff₀ (by positivity)]
    exact ⟨by positivity, by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]⟩

end Domains.Biology.Biochemistry.CoOrientationalOrder
