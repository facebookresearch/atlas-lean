/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **A selector has precisely its routing-cell spectra on the singleton data frequencies.**
Let an arbitrary map from independent fair address bits select one of finitely many
independent fair data signs, with the two input blocks independent of each other.
The joint coefficient for data label $T$ vanishes unless $T$ consists of one
index; in that case it is the address coefficient of the indicator of the corresponding
cell. Under independent address and data noise, the selector stability is the data
correlation times the probability of routing to the same index on the two addresses. This
interpretation uses correlations in $[-1,1]$; the polynomial identity holds for all real rates.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 1.8, p. 25, gives the parity coefficient formula; Theorem
2.49, p. 56, gives the spectral expression for noise stability. The complete spectrum and the
two-rate collision law for an arbitrary address map selecting a fair data sign are proved here. -/
theorem cube_selector_routing_spectrum {n m : ℕ} (route : BoolCube n → Fin m) (r t : ℝ) :
    let F := fun x (y : BoolCube m) => cubeVal (y (route x))
    let cell := fun j x => if route x=j then (1:ℝ) else 0
    let C := fun S T => 𝔼 x,𝔼 y,F x y*cubeChi n S x*cubeChi m T y
    let K := fun x z : BoolCube n => ∏ i,(1+r*cubeVal (x i)*cubeVal (z i))/2
    let P := fun y v : BoolCube m => ∏ i,(1+t*cubeVal (y i)*cubeVal (v i))/2
    (∀ S T,C S T=∑ j : Fin m,if T={j} then boolFourierCoeff n (cell j) S else 0) ∧
      (𝔼 x,𝔼 y,∑ z,∑ v,K x z*P y v*(F x y*F z v))=
        t*(𝔼 x,∑ z,if route x=route z then K x z else 0) := by
  classical
  intro F cell C K P
  have orth i T : (𝔼 y : BoolCube m,cubeVal (y i)*cubeChi m T y)=if T={i} then 1 else 0 := by
    simp_rw [←cubeChi_singleton]; rw [←boolFourierCoeff_eq_expect,boolFourierCoeff_cubeChi]
    simp [eq_comm]
  constructor
  · intro S T; dsimp only [C,F]
    simp_rw [mul_right_comm (cubeVal _) (cubeChi n S _),←expect_mul,orth]
    have form x : (if T={route x} then (1:ℝ) else 0)*cubeChi n S x=
        ∑ j : Fin m,if T={j} then cell j x*cubeChi n S x else 0 := by
      rw [sum_eq_single (route x)]; · simp [cell,ite_mul]
      · intro j _ ne; simp [cell,Ne.symm ne]
      · simp
    simp_rw [form,expect_sum_comm]; apply sum_congr rfl; intro j _
    split_ifs <;> simp [boolFourierCoeff_eq_expect]
  · have one x y z : (∑ v,K x z*P y v*(F x y*F z v))=
        K x z*F x y*(t*cubeVal (y (route z))) := by
      have avg := congrFun (boolNoiseOp_cubeChi (n := m) t {route z}) y
      simp only [boolNoiseOp,card_singleton,pow_one,cubeChi_singleton] at avg
      change (∑ v,_)=_*_; rw [←avg,mul_sum]; apply sum_congr rfl; intro v _; dsimp only [P,F]; ring
    have each x z : (𝔼 y,K x z*F x y*(t*cubeVal (y (route z))))=
        t*(if route x=route z then K x z else 0) := by
      have eq y : K x z*F x y*(t*cubeVal (y (route z)))=
          (t*K x z)*(cubeVal (y (route x))*cubeChi m {route z} y) := by simp [F]; ring
      simp_rw [eq,←mul_expect,orth]; by_cases same : route x=route z <;> simp [same,eq_comm]
    have address x : (𝔼 y,∑ z,K x z*F x y*(t*cubeVal (y (route z))))=
        t*(∑ z,if route x=route z then K x z else 0) := by
      rw [expect_sum_comm]; simp_rw [each]; rw [mul_sum]
    simp_rw [one,address,←mul_expect]

end BooleanCube
