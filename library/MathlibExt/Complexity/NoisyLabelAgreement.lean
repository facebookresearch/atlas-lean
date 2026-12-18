/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import MathlibExt.Analysis.Fourier.BooleanCubeFriedgut

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Agreement of two label maps on positively correlated bit strings.**
Let $F,G$ map $n$ independent uniform signs into the same finite alphabet. From the first
word form the second by independently preserving each sign with probability $(1+r)/2$,
where $0\le r\le1$. If $P$ is the probability of equal labels and $u_c,v_c$ are the two
uniform marginal label probabilities, then $P^2\le(\sum_c u_c^q)(\sum_c v_c^q)$ for
$q=2/(1+r)$. When both label distributions are uniform on $m>0$ symbols this gives
$P\le m^{-(1-r)/(1+r)}$. The two maps need not be identical.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, The Small-Set Expansion Theorem, p. 264 (compare Corollary 9.8, p. 254),
bounds joint membership in one set. Exercise 9.13, p. 272, asks about self-agreement for one
unbiased labeling. The comparison for two maps with arbitrary marginals is proved here. -/
theorem noisy_label_agreement {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    (F G : BoolCube n → C) (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
    let μ := fun (H : BoolCube n → C) (c : C) => 𝔼 x, if H x=c then (1:ℝ) else 0
    let P := 𝔼 x, ∑ y : BoolCube n, (∏ i, (1+r*cubeVal (x i)*cubeVal (y i))/2) *
      (if F x=G y then (1:ℝ) else 0)
    let q := 2/(1+r)
    P^2 ≤ (∑ c, μ F c^q)*(∑ c, μ G c^q) ∧
      ((∀ c, μ F c=1/Fintype.card C) → (∀ c, μ G c=1/Fintype.card C) →
        P ≤ (Fintype.card C:ℝ)^(-(1-r)/(1+r))) := by
  classical
  intro μ P q
  let H (f : BoolCube n → C) c (x : BoolCube n) : ℝ := if f x=c then 1 else 0
  let h (f : BoolCube n → C) (u : C × Finset (Fin n)) :=
    Real.sqrt (r^u.2.card)*boolFourierCoeff n (H f u.1) u.2
  have corr (f g : BoolCube n → C) : (∑ c, 𝔼 x,H f c x*boolNoiseOp r (H g c) x) =
      ∑ u : C × Finset (Fin n),h f u*h g u := by
    simp_rw [expect_mul_boolNoiseOp_eq_sum]; rw [Fintype.sum_prod_type]; apply sum_congr rfl
    intro c _; apply sum_congr rfl; intro S _; dsimp only [h];
    rw [mul_mul_mul_comm, ← sq,Real.sq_sqrt (pow_nonneg hr.1 _)]; ring
  have prob : P = ∑ u,h F u*h G u := by
    rw [← corr, ← expect_sum_comm]; apply expect_congr rfl; intro x _
    suffices (∑ y : BoolCube n, if F x=G y then
        (∏ i, (1+r*cubeVal (x i)*cubeVal (y i))/2) else 0) =
        ∑ y : BoolCube n, if G y=F x then (∏ i, (1+r*cubeVal (x i)*cubeVal (y i))/2) else 0 by
      simpa [H,boolNoiseOp,mul_ite,ite_mul] using this
    apply sum_congr rfl; intro y _
    by_cases eq : F x=G y <;> simp [eq,Ne.symm]
  have energy f : ∑ u,h f u^2 ≤ ∑ c,μ f c^q := by
    simp only [sq, ← corr]; apply sum_le_sum; intro c _
    exact boolNoiseStab_le_rpow_of_indicator hr.1 hr.2 (f := H f c) (by
      intro x; dsimp [H]; split <;> simp)
  have cs := sum_mul_sq_le_sq_mul_sq univ (h F) (h G)
  rw [← prob] at cs
  have posμ c : 0 ≤ μ F c := expect_nonneg fun x _ => by split <;> norm_num
  have bound : P^2 ≤ (∑ c,μ F c^q)*(∑ c,μ G c^q) :=
    cs.trans (mul_le_mul (energy F) (energy G) (sum_nonneg fun u _ => sq_nonneg _)
    (sum_nonneg fun c _ => Real.rpow_nonneg (posμ c) _))
  refine ⟨bound,?_⟩; intro uniformF uniformG
  let m : ℝ := Fintype.card C
  have mp : 0<m := by dsimp [m]; exact_mod_cast (Fintype.card_pos (α := C))
  have a : m*(1/m)^q = m^(-(1-r)/(1+r)) := by
    calc m*(1/m)^q = m^(1:ℝ)*m^(-q) := by rw [Real.rpow_one,one_div,
           Real.inv_rpow mp.le,Real.rpow_neg mp.le]
         _ = _ := by
           rw [← Real.rpow_add mp]; congr 1; dsimp [q]
           field_simp [show 1+r≠0 by linarith [hr.1]]; ring
  simp_rw [uniformF,uniformG,sum_const,card_univ,nsmul_eq_mul] at bound
  change P^2 ≤ (m*(1/m)^q)*(m*(1/m)^q) at bound; rw [a] at bound
  nlinarith only [bound,Real.rpow_nonneg mp.le (-(1-r)/(1+r)),sq_nonneg (P-m^(-(1-r)/(1+r)))]

end BooleanCube
