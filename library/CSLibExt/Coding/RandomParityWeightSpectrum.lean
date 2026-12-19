/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Index
import MathlibExt.InformationTheory.HammingBall

namespace Cslib.CodingTheory

open Finset Matrix
open scoped Matrix

private lemma kernel_count {n m : ℕ} (x : Fin n → ZMod 2) (hx : x ≠ 0) :
    let M := Matrix (Fin m) (Fin n) (ZMod 2)
    (univ.filter (fun H : M => H *ᵥ x = 0)).card * 2^m = Fintype.card M := by
  classical
  let M := Matrix (Fin m) (Fin n) (ZMod 2)
  let e : M →+ (Fin m → ZMod 2) := {
    toFun := fun H => H *ᵥ x
    map_zero' := zero_mulVec _
    map_add' := fun H G => add_mulVec _ _ _ }
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by contrapose! hx; funext j; exact hx j
  have surj : Function.Surjective e := by
    intro y; refine ⟨Matrix.of (fun j => Pi.single i (y j / x i)), ?_⟩
    funext j; change Pi.single i (y j / x i) ⬝ᵥ x = y j
    rw [single_dotProduct,div_mul_cancel₀ _ hi]
  have h := AddSubgroup.card_ker_mul_card_of_surjective surj
  have hc : Nat.card e.ker = (univ.filter (fun H : M => H *ᵥ x = 0)).card := by
    let t := univ.filter (fun H : M => H *ᵥ x = 0)
    let iso : e.ker ≃ t := Equiv.subtypeEquivRight (fun H => by simp [t,e,AddMonoidHom.mem_ker])
    rw [Nat.card_congr iso,Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [hc,Nat.card_eq_fintype_card (α := Fin m → ZMod 2), Fintype.card_fun, ZMod.card,
    Fintype.card_fin,Nat.card_eq_fintype_card] at h
  exact h

/-- **Mean weight spectrum of a random binary parity-check code.** In the ensemble of all
$m$-by-$n$ binary check matrices, without conditioning on their rank, the expected number
of kernel words of positive weight $w$ is $\binom nw 2^{-m}$. The zero word is always in the
code and is excluded from this formula.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*,
August 26, 2025, Exercise 11.15(2), pp. 230–231, asks for the mean weight counts of
independent Bernoulli parity checks in a sparse ensemble. The positive-weight formula for
uniformly random binary matrices with arbitrary dimensions and no rank conditioning is proved
here. <https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf>
The statement and proof here are this formalization’s own. -/
public theorem random_parity_weight_spectrum (n m w : ℕ) (hw : 0 < w) :
    let M := Matrix (Fin m) (Fin n) (ZMod 2)
    let S := univ.filter fun x : Fin n → ZMod 2 => hammingNorm x = w
    (∑ H : M, ((S.filter fun x => LinearCode.syndrome H x = 0).card : ℝ)) / Fintype.card M =
      n.choose w / (2:ℝ)^m := by
  classical
  intro M S
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  have sub : Hamming.ball (0 : Fin n → ZMod 2) k ⊆ Hamming.ball 0 (k+1) := fun x hx =>
    Hamming.mem_ball.mpr ((Hamming.mem_ball.mp hx).trans (Nat.le_succ k))
  have eq : S = Hamming.ball (0 : Fin n → ZMod 2) (k+1) \ Hamming.ball 0 k := by
    ext x; simp [S, Hamming.mem_ball,hammingDist_zero_left]; omega
  have cnt : S.card = n.choose (k+1) := by
    rw [eq,card_sdiff_of_subset sub,Hamming.card_ball,Hamming.card_ball,sum_range_succ]
    simp
  have nn : Nonempty M := ⟨0⟩
  have top : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have expand (H : M) : ((S.filter (fun x => LinearCode.syndrome H x = 0)).card : ℝ) =
      ∑ x ∈ S, if H *ᵥ x = 0 then (1:ℝ) else 0 := by
    simp only [← sum_filter, sum_const, nsmul_eq_mul,mul_one]; rfl
  simp_rw [expand]; rw [sum_comm]
  have per (x : Fin n → ZMod 2) (hx : x ∈ S) :
      (∑ H : M, if H *ᵥ x = 0 then (1:ℝ) else 0) = Fintype.card M / (2:ℝ)^m := by
    have hn : x ≠ 0 := by intro h; simp [S,h] at hx
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,eq_div_iff (by positivity)]
    exact_mod_cast kernel_count (m := m) x hn
  rw [sum_congr rfl per,sum_const,nsmul_eq_mul,cnt]; field_simp

end Cslib.CodingTheory
