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

/-- **The sharp stability cost per unit of Fourier tail energy is $1-r^k$.**
Fix $0<r<1$ and an attainable positive degree $k$. The loss from mean square to stability
at $r$ is at least $1-r^k$ times the energy at degrees at least $k$. Equality requires and
suffices that only degrees zero and $k$ carry energy. No larger universal factor works.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition. The inequality is the argument of the proof of Proposition 3.3, p. 70,
which uses that $1-\rho^{d}$ is nonnegative and nondecreasing in $d$; Exercise 3.3, p. 86,
extends that proposition to real-valued functions with
$\mathbf{E}[f^2]-\mathrm{Stab}_{1-\delta}[f]$. Proposition 3.3 and Exercise 3.3 do not state
that $1-r^k$ is the largest admissible factor or which functions attain equality; both are
proved here. -/
theorem sharp_degree_tail_price {n : ℕ} (k : ℕ) (hk : 0 < k) (kn : k ≤ n)
    (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    let tail := fun f : BoolCube n → ℝ =>
      ∑ S : Finset (Fin n) with k ≤ S.card,boolFourierCoeff n f S^2
    let loss := fun f : BoolCube n → ℝ => (𝔼 x,f x^2)-boolNoiseStab r f
    (∀ f,(1-r^k)*tail f ≤ loss f) ∧
      (∀ f,(1-r^k)*tail f=loss f ↔ ∀ S : Finset (Fin n),
        S.card≠0 → S.card≠k → boolFourierCoeff n f S=0) ∧
      ∀ a : ℝ,(∀ f,a*tail f ≤ loss f) ↔ a ≤ 1-r^k := by
  classical
  intro tail loss
  let gap := fun d : ℕ => (1-r^d)-(if k≤d then 1-r^k else 0)
  have anti : StrictAnti (fun d : ℕ => r^d) := pow_right_strictAnti₀ hr.1 hr.2
  have nn d : 0 ≤ gap d := by
    dsimp [gap]; split_ifs with h
    · linarith only [anti.antitone h]
    · linarith only [pow_le_one₀ hr.1.le hr.2.le (n := d)]
  have strict d (nz : d≠0) (ne : d≠k) : 0<gap d := by
    dsimp [gap]; split_ifs with h
    · linarith only [anti (lt_of_le_of_ne h ne.symm)]
    · have a := anti (Nat.pos_of_ne_zero nz); simpa using a
  have iden f : loss f-(1-r^k)*tail f=∑ S : Finset (Fin n),gap S.card*boolFourierCoeff n f S^2 := by
    dsimp only [loss,tail,gap]
    rw [expect_sq_eq_sum_boolFourierCoeff_sq,boolNoiseStab_eq_sum,sum_filter,mul_sum,
      ←sum_sub_distrib,←sum_sub_distrib]; apply sum_congr rfl; intro S _; split_ifs <;> ring
  have lb f : (1-r^k)*tail f ≤ loss f := by
    have e := sum_nonneg (s := univ)
      (fun S _ => mul_nonneg (nn S.card) (sq_nonneg (boolFourierCoeff n f S)))
    linarith only [iden f,e]
  refine ⟨lb,?_,?_⟩
  · intro f
    have e : (1-r^k)*tail f=loss f ↔
        (∑ S : Finset (Fin n),gap S.card*boolFourierCoeff n f S^2)=0 := by
      rw [←iden]; constructor <;> intro eq <;> linarith
    rw [e,sum_eq_zero_iff_of_nonneg (fun S _ => mul_nonneg (nn _) (sq_nonneg _))]; constructor
    · intro h S nz ne
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (h S (mem_univ _))).resolve_left
        (strict _ nz ne).ne')
    · intro h S _; by_cases z : S.card=0
      · simp [gap,z,Nat.not_le.mpr hk]
      · by_cases e : S.card=k <;> simp [gap,e,h S z]
  · intro a; constructor
    · intro bound
      obtain ⟨S,_,card⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using kn)
      have eq := bound (cubeChi n S); dsimp only [tail,loss] at eq
      rw [expect_sq_eq_sum_boolFourierCoeff_sq,boolNoiseStab_eq_sum] at eq
      simpa [boolFourierCoeff_cubeChi,ite_pow,mul_ite,card] using eq
    · intro h f
      exact (mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq_nonneg _)).trans (lb f)

end BooleanCube
