/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

namespace InformationTheory

open Real
open scoped InnerProductSpace

/-- **Elias feedback sends the residual at constant power.** Model centered signals in a real
inner product space, with squared norm giving mean-square energy. Let $r_n$ be the residual
before transmission $n+1$, initially nonzero; let noise $z_n$ be orthogonal to $r_n$ and have
energy $v>0$. At power $P>0$ the sender transmits $x_n=\sqrt P\,r_n/\|r_n\|$. Given
$y_n=x_n+z_n$, the receiver adds $a_n y_n$ to its estimate, with
$a_n=\|r_n\|\sqrt P/(P+v)$. Every transmission then has energy $P$, the updated residual is
orthogonal to $y_n$, and after $n$ uses its energy is $\|r_0\|^2(v/(P+v))^n$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §23.3.3, pp. 457–459, gives Elias’ Gaussian feedback scheme (Fig. 23.5) and
the residual variance in terms of capacity. The last fraction on p. 459 prints signal power in
the numerator. This formalization derives the noise-power factor $v/(P+v)$ from the orthogonal
projection update, without a Gaussian assumption.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem elias_feedback_mse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r z : ℕ → E) (P v : ℝ) (hp : 0 < P) (hv : 0 < v) (h0 : r 0 ≠ 0)
    (hz : ∀ n, ‖z n‖ ^ 2 = v) (orth : ∀ n, ⟪r n, z n⟫_ℝ = 0) :
    let x := fun n => (√P/‖r n‖) • r n
    let y := fun n => x n + z n
    let a := fun n => ‖r n‖*√P/(P+v)
    (∀ n, r (n+1) = r n - a n • y n) → ∀ n,
      ‖r n‖^2 = ‖r 0‖^2*(v/(P+v))^n ∧ ‖x n‖^2 = P ∧ ⟪r (n+1),y n⟫_ℝ = 0 := by
  intro x y a update
  have pv := add_pos hp hv
  have step (n) (pos : 0 < ‖r n‖) : ‖x n‖^2 = P ∧ ⟪r (n+1),y n⟫_ℝ = 0 ∧
      ‖r (n+1)‖^2 = ‖r n‖^2*(v/(P+v)) := by
    have xx : ‖x n‖^2 = P := by
      dsimp only [x]
      rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_pow, sq_sqrt hp.le]; field_simp
    have cross : ⟪x n,z n⟫_ℝ = 0 := by simp [x,inner_smul_left,orth]
    have yy : ⟪y n,y n⟫_ℝ = P+v := by
      dsimp only [y]; rw [inner_add_left,inner_add_right,inner_add_right,
        show ⟪z n,x n⟫_ℝ = 0 from (real_inner_comm ..).trans cross,
        cross,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,xx,hz]; ring
    have ry : ⟪r n,y n⟫_ℝ = ‖r n‖*√P := by
      dsimp only [y,x]
      rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,orth,add_zero]
      field_simp
    have residual : ⟪r (n+1),y n⟫_ℝ = 0 := by
      rw [update,inner_sub_left,real_inner_smul_left,yy,ry]; dsimp [a]; field_simp; ring
    refine ⟨xx,residual,?_⟩
    have split : ⟪r (n+1),r (n+1)⟫_ℝ = ⟪r (n+1),r n⟫_ℝ := by
      conv_lhs => rhs; rw [update n]
      rw [inner_sub_right,real_inner_smul_right,residual,mul_zero,sub_zero]
    rw [← real_inner_self_eq_norm_sq,split,update n,inner_sub_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,show ⟪y n,r n⟫_ℝ = ‖r n‖*√P from (real_inner_comm ..).trans ry]
    dsimp only [a]; field_simp; nlinarith [sq_sqrt hp.le,
      congrArg (fun b => ‖r n‖^2*b) (sq_sqrt hp.le)]
  have energy (n) : ‖r n‖^2 = ‖r 0‖^2*(v/(P+v))^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have nz : 0 < ‖r n‖^2 := ih ▸
        mul_pos (sq_pos_of_pos (norm_pos_iff.mpr h0)) (pow_pos (div_pos hv pv) _)
      have pos : 0 < ‖r n‖ := lt_of_le_of_ne (norm_nonneg _)
        (fun h => by rw [← h] at nz; norm_num at nz)
      rw [(step n pos).2.2,ih,pow_succ]; ring
  intro n; have nz : 0 < ‖r n‖^2 := (energy n) ▸ mul_pos (sq_pos_of_pos (norm_pos_iff.mpr h0))
    (pow_pos (div_pos hv pv) _)
  have pos : 0 < ‖r n‖ := lt_of_le_of_ne (norm_nonneg _)
        (fun h => by rw [← h] at nz; norm_num at nz)
  exact ⟨energy n,(step n pos).1,(step n pos).2.1⟩

end InformationTheory
