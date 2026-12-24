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

/-- **Multiplication by a fresh sign moves noise stability into the new coordinate.**
Give an independent fair bit $z$ to a real cube score $g$ and form $h(z,x)=zg(x)$ in sign
notation; write $\hat h(T)$ for its Walsh coefficient at a set $T$ of coordinates among $z$
and the old ones. The coefficients at sets without $z$ vanish, and $\hat h(\{z\}\cup S)$ is
$\hat g(S)$. For every real number $r$ (with $r^0=1$):
$\sum_{T\ni z} r^{|T|-1}\hat h(T)^2=\mathrm{Stab}_r[g]$;
$\sum_T r^{|T|}\hat h(T)^2=r\,\mathrm{Stab}_r[g]$; and for each old coordinate $i$,
$\sum_{T\ni i} r^{|T|-1}\hat h(T)^2=r\sum_{S\ni i} r^{|S|-1}\hat g(S)^2$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.5(d), p. 164, and the example on p. 146, which ask about the
new coordinate in a sign times majority. The spectral identities for both the new and old
coordinates, the Walsh shift, and the spectral sum for the whole score are proved here for
arbitrary real scores; no majority-specific numerical bound is claimed. -/
theorem fresh_sign_influence_shift {n : ℕ} (g : BoolCube n → ℝ) (r : ℝ) :
    let C := fun (b : Bool) (S : Finset (Fin n)) => 𝔼 z : Bool, 𝔼 x : BoolCube n,
      cubeVal z * g x * (if b then cubeVal z else 1) * cubeChi n S x
    let deg := fun (b : Bool) (S : Finset (Fin n)) => (if b then 1 else 0) + S.card
    (∀ S, C false S = 0 ∧ C true S = boolFourierCoeff n g S) ∧
      (∑ S, r^(deg true S-1)*(C true S)^2) = boolNoiseStab r g ∧
      (∑ b : Bool, ∑ S, r^(deg b S)*(C b S)^2) = r*boolNoiseStab r g ∧
      ∀ i : Fin n, (∑ b : Bool, ∑ S : Finset (Fin n) with i ∈ S, r^(deg b S-1)*(C b S)^2) =
        r * ∑ S : Finset (Fin n) with i ∈ S, r^(S.card-1)*boolFourierCoeff n g S^2 := by
  classical
  intro C deg
  have c S : C false S = 0 ∧ C true S = boolFourierCoeff n g S := by
    dsimp only [C]; rw [boolFourierCoeff_eq_expect]
    have fair (v : Bool → ℝ) : (𝔼 z : Bool, v z) = (v true + v false)/2 := by
      rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]; norm_num
    simp only [fair,Bool.false_eq_true,ite_false,ite_true,cubeVal_true,cubeVal_false,
      one_mul,mul_one,
      mul_neg_one,neg_neg,neg_mul,expect_neg_distrib]
    constructor <;> simp
  refine ⟨c, ?_, ?_, ?_⟩
  · simp only [deg,ite_true,Nat.add_sub_cancel_left, (c _).2, boolNoiseStab_eq_sum]
  · rw [Fintype.sum_bool,boolNoiseStab_eq_sum,mul_sum]
    simp only [(c _).1,(c _).2,zero_pow two_ne_zero,
      mul_zero,sum_const_zero,add_zero,deg,ite_true, pow_add,pow_one]; apply sum_congr rfl
    intro S _; ring
  · intro i; rw [Fintype.sum_bool,mul_sum]
    simp only [(c _).1,(c _).2,zero_pow two_ne_zero,mul_zero,
      sum_const_zero,add_zero,deg,ite_true,Nat.add_sub_cancel_left]
    apply sum_congr rfl; intro S hS
    have pos := card_pos.mpr (show S.Nonempty from ⟨i,(mem_filter.mp hS).2⟩)
    rw [show r^S.card = r * r^(S.card-1) by
      conv_lhs => rw [← Nat.sub_add_cancel pos]; rw [pow_succ]; ring]
    ring

end BooleanCube
