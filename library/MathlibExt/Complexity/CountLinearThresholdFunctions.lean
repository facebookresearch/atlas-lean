/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeSpectral
public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Counting linear threshold truth tables.** On $n$ bits there are at most
$(2^n+1)^{n+1}$ different Boolean functions admitting a strict affine separator. The count is
of functions, so distinct real representations of the same truth table are counted only once.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 5.4(a), p. 134, poses as an exercise an upper bound of $2^{n^2+O(n)}$
on the number of linear threshold functions and hints at Chow’s theorem (Theorem 5.1, p. 114). The
specific finite bound $(2^n+1)^{n+1}$ is proved here. -/
theorem count_linear_threshold_functions (n : ℕ) :
    let L := {f : BoolCube n → Bool // ∃ ℓ : BoolCube n → ℝ, MultilinearDegreeLE n ℓ 1 ∧
      ∀ x, 0 < cubeVal (f x) * ℓ x}
    Nat.card L ≤ (2^n+1)^(n+1) := by
  classical
  intro L
  let freq : Option (Fin n) → Finset (Fin n) := fun i => i.elim ∅ singleton
  let matchSet (f : L) (i : Option (Fin n)) := univ.filter fun x =>
    cubeVal (f.val x) * cubeChi n (freq i) x = 1
  let encode (f : L) (i : Option (Fin n)) : Fin (2^n+1) :=
    ⟨(matchSet f i).card,Nat.lt_succ_of_le ((card_filter_le ..).trans_eq (by simp [BoolCube]))⟩
  have val (f : L) (i) : boolFourierCoeff n (fun x => cubeVal (f.val x)) (freq i) =
      (2*(encode f i).val - (2:ℝ)^n) / 2^n := by
    rw [boolFourierCoeff_eq_sum_div_two_pow]; congr 1
    have e x : cubeVal (f.val x) * cubeChi n (freq i) x =
        2*(if x ∈ matchSet f i then (1:ℝ) else 0)-1 := by
      rcases cubeChi_eq_one_or_neg_one (freq i) x with a|a <;> cases b : f.val x <;>
        norm_num [matchSet,a,b]
    simp_rw [e]; simp [encode,sum_sub_distrib,BoolCube,mul_comm]
  have inj : Function.Injective (fun f : L => encode f) := by
    intro f g h
    obtain ⟨ℓ,d,sep⟩ := f.property
    have sg (b : Bool) : cubeVal b = 1 ∨ cubeVal b = -1 := by cases b <;> simp
    have eq := eq_of_boolFourierCoeff_eq_of_ltf d sep (fun x => sg (f.val x))
      (fun x => sg (g.val x))
    have he (S : Finset (Fin n)) (hS : S.card ≤ 1) : ∃ i, freq i = S := by
      by_cases z : S = ∅
      · exact ⟨none,z.symm⟩
      · have c : S.card = 1 := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr z); omega
        obtain ⟨j,rfl⟩ := card_eq_one.mp c; exact ⟨some j,rfl⟩
    have same := eq (fun S hS => by
      obtain ⟨i,rfl⟩ := he S hS; rw [val,val,show encode f i = encode g i from congrFun h i])
    apply Subtype.ext; funext x
    have v : cubeVal (g.val x) = cubeVal (f.val x) := congrFun same x
    cases e : f.val x <;> cases t : g.val x <;> first | rfl | norm_num [e,t] at v
  have b := Nat.card_le_card_of_injective _ inj
  simpa [Nat.card_eq_fintype_card] using b

end BooleanCube
