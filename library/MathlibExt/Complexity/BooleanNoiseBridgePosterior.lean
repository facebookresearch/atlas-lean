/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset

/-- **The midpoint of a two-step cube noise bridge has independent biased bits.**
Start at $x$, draw $Z$ from $K_r(x,\cdot)$, then draw $Y$ from $K_s(Z,\cdot)$ with fresh noise
independent of the first step, with $|r|,|s|<1$, and condition on $Y=y$. The endpoint likelihood
is the transition weight at rate $rs$. The conditional probability of a midpoint
$z$ factors over its signs, with means $m_i=(rx_i+sy_i)/(1+rsx_iy_i)$. The mean of any
midpoint parity on $S$ is $\prod_{i\in S}m_i$, including the normalization for empty $S$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.40, p. 53, gives the signed cube-noise distribution, and
Exercise 2.32, p. 63, asks for composition. The normalized intermediate law for given endpoints,
its product structure and all conditional parity means for interior rates are proved here. -/
theorem boolean_noise_bridge_posterior {n : ℕ} (r s : ℝ) (hr : |r| < 1) (hs : |s| < 1)
    (x y : BoolCube n) :
    let K := fun (t : ℝ) (u v : BoolCube n) => ∏ i, (1+t*cubeVal (u i)*cubeVal (v i))/2
    let m := fun i => (r*cubeVal (x i)+s*cubeVal (y i))/(1+r*s*cubeVal (x i)*cubeVal (y i))
    let q := fun z => K r x z*K s z y/K (r*s) x y
    0 < K (r*s) x y ∧ (∑ z, K r x z*K s z y)=K (r*s) x y ∧
      (∀ z, q z=∏ i, (1+m i*cubeVal (z i))/2) ∧
      ∀ S : Finset (Fin n), (∑ z,q z*cubeChi n S z)=∏ i∈S,m i := by
  classical
  intro K m q
  have small : |r*s|<1 := by
    rw [abs_mul]
    have h := mul_le_mul_of_nonneg_left hs.le (abs_nonneg r)
    rw [mul_one] at h; exact h.trans_lt hr
  have den i : 0 < 1+r*s*cubeVal (x i)*cubeVal (y i) := by
    have e := abs_lt.mp small
    cases x i <;> cases y i <;>
      simp only [cubeVal_true,cubeVal_false,mul_one,mul_neg_one,neg_neg] <;> linarith
  have pos : 0 < K (r*s) x y := prod_pos fun i _ => div_pos (den i) (by norm_num)
  have law z : q z=∏ i, (1+m i*cubeVal (z i))/2 := by
    dsimp only [q,K]; rw [←prod_mul_distrib,←prod_div_distrib]; apply prod_congr rfl; intro i _
    let L := r*cubeVal (x i); let T := s*cubeVal (y i)
    have eq : r*s*cubeVal (x i)*cubeVal (y i)=L*T := by dsimp [L,T]; ring
    have eq' : s*cubeVal (z i)*cubeVal (y i)=T*cubeVal (z i) := by dsimp [T]; ring
    have hd := (den i).ne'; rw [eq] at hd
    dsimp only [m]; rw [eq,eq']; change ((1+L*cubeVal (z i))/2*((1+T*cubeVal (z i))/2))/
      ((1+L*T)/2)=(1+((L+T)/(1+L*T))*cubeVal (z i))/2
    cases z i <;> simp only [cubeVal_true,cubeVal_false] <;> field_simp [hd] <;> ring
  have moment S : (∑ z,q z*cubeChi n S z)=∏ i∈S,m i := by
    let e := fun i (b : Bool) => if i∈S then cubeVal b else (1:ℝ)
    have chi z : cubeChi n S z=∏ i,e i (z i) := by simp [e,cubeChi]
    rw [show (∑ z,q z*cubeChi n S z)=∑ z : BoolCube n,∏ i, ((1+m i*cubeVal (z i))/2)*e i (z i) by
      apply sum_congr rfl; intro z _; rw [law,chi,prod_mul_distrib]]
    rw [←Fintype.prod_sum (fun i (b : Bool) => ((1+m i*cubeVal b)/2)*e i b)]
    have one i : (∑ b : Bool, ((1+m i*cubeVal b)/2)*e i b) = if i∈S then m i else 1 := by
      rw [Fintype.sum_bool]; by_cases h : i∈S <;> simp [e,h] <;> ring
    simp_rw [one]; simp
  have norm : (∑ z,q z)=1 := by simpa using moment ∅
  dsimp only [q] at norm; rw [←sum_div] at norm
  exact ⟨pos,(div_eq_one_iff_eq pos.ne').mp norm,law,moment⟩

end BooleanCube
