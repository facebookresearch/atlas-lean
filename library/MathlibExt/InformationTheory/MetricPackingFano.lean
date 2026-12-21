/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.Fano
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **Fano lower bound for estimating a member of a metric packing.**
Take a uniform prior on $M\ge2$ points of a metric space with pairwise distance at least
$\epsilon>0$. For a nonempty finite observation alphabet suppose every conditional
observation probability is positive. Whatever metric-valued estimator is used, its probability
of error by distance at least $\epsilon/2$ is at least $1-(I+\log 2)/\log M$, where $I$ is
mutual information in nats between the parameter and the observation. The estimate need not
belong to the packing. Multiplying the bound by $\epsilon/2$ also lower-bounds mean distance.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §31.4, proof of Theorem 31.3, pp. 599–600. The uniform prior on a fixed
packing gives the mutual-information bound before (31.10) replaces it by channel capacity.
Here the mean-distance bound follows by multiplying the tail bound by half the separation.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem metric_packing_fano {J Y E : Type*} [Fintype J] [Nonempty J]
    [Fintype Y] [Nonempty Y] [MetricSpace E] (M : 2 ≤ Fintype.card J) (v : J → E) {ε : ℝ}
    (hε : 0 < ε) (sep : ∀ i j, i ≠ j → ε ≤ dist (v i) (v j))
    (W : J → Y → ℝ) (hw : ∀ i y, 0 < W i y) (hn : ∀ i, ∑ y, W i y = 1) (f : Y → E) :
    let m := (Fintype.card J : ℝ)
    let p := fun i y => W i y/m
    let q := fun y => ∑ i, p i y
    let I := ∑ i, ∑ y, p i y*log (W i y/q y)
    let L := 1-(I+log 2)/log m
    L ≤ (∑ i, ∑ y, if ε/2 ≤ dist (v i) (f y) then p i y else 0) ∧
      ε/2*L ≤ ∑ i, ∑ y, p i y*dist (v i) (f y) := by
  classical
  intro m p q I L
  have m2 : (2:ℝ) ≤ m := by dsimp only [m]; exact_mod_cast M
  have m0 : 0<m := by linarith
  have pp i y : 0 < p i y := div_pos (hw i y) m0
  have qq y : 0 < q y := sum_pos (fun i _ => pp i y) univ_nonempty
  have norm : ∑ i, ∑ y, p i y = 1 := by
    dsimp only [p]; simp only [← sum_div,hn,sum_const,card_univ,nsmul_eq_mul]
    change m*1/m = 1; field_simp
  choose g hg best using fun y => exists_min_image univ (fun i => dist (v i) (f y)) univ_nonempty
  let err := ∑ y, ∑ i, if g y ≠ i then p i y else 0
  let H := -(∑ i, ∑ y, p i y*log (p i y/q y))
  have eq : I = log m-H := by
    have w i y : log (W i y/q y) = log (p i y/q y)+log m := by
      rw [← log_mul (div_pos (pp i y) (qq y)).ne' m0.ne']; congr 1; dsimp [p]; field_simp
    dsimp only [I,H]; simp_rw [w,mul_add,sum_add_distrib,← sum_mul,norm]; ring
  have fi := MathlibExt.InformationTheory.Fano.fano_inequality_general p pp norm g M
  change H ≤ -err*log err-(1-err)*log (1-err)+err*log ((Fintype.card J-1 : ℕ):ℝ) at fi
  have he : 0 ≤ err := sum_nonneg fun y _ => sum_nonneg fun i _ => by split <;> simp [(pp i y).le]
  have cap : H ≤ log 2+err*log m := by
    have eh : -err*log err-(1-err)*log (1-err) = binEntropy err := by
      simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]; ring
    rw [eh] at fi
    refine fi.trans (add_le_add binEntropy_le_log_two (mul_le_mul_of_nonneg_left ?_ he))
    exact log_le_log (by exact_mod_cast (by omega : 0 < Fintype.card J-1))
      (by dsimp only [m]; exact_mod_cast Nat.sub_le (Fintype.card J) 1)
  have miss : err ≤ ∑ i, ∑ y, if ε/2 ≤ dist (v i) (f y) then p i y else 0 := by
    dsimp only [err]; rw [sum_comm]; apply sum_le_sum; intro i _; apply sum_le_sum; intro y _
    by_cases h : g y = i
    · simp [h]; split <;> simp [(pp i y).le]
    · have far := sep i _ (Ne.symm h); have d := dist_triangle (v i) (f y) (v (g y))
      rw [dist_comm (f y)] at d; have b := best y i (mem_univ _)
      have hfar : ε/2 ≤ dist (v i) (f y) := by linarith
      simp [h,hfar]
  have logm := log_pos (by linarith : 1<m)
  have prob : L ≤ err := by
    dsimp only [L]; rw [sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ logm]; linarith
  refine ⟨prob.trans miss,
    (mul_le_mul_of_nonneg_left (prob.trans miss) (by positivity : 0 ≤ ε/2)).trans ?_⟩
  simp_rw [mul_sum]; apply sum_le_sum; intro i _; apply sum_le_sum; intro y _; split
  · rename_i h; rw [mul_comm]; exact mul_le_mul_of_nonneg_left h (pp i y).le
  · simp [(mul_nonneg (pp i y).le dist_nonneg)]

end InformationTheory
