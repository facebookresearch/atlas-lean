/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators

namespace InformationTheory

open Finset Real

/-- **The ternary confusion channel loses exactly one bit per use of its confusion symbol.**
Two inputs transmit their respective binary labels without noise, while a third input emits
a fair bit. Give the third input mass $s\in[0,1]$ and the label-one input mass
$r\in[0,1-s]$. Mutual information in nats is $h(r+s/2)-s\log 2$, where $h$ denotes binary
entropy. At fixed $s$ its largest value is $(1-s)\log 2$, attained only when the noiseless
inputs share their remaining mass equally. The unrestricted capacity is one bit and requires
zero weight on the confusion symbol.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, online
version 7.2 (2005), §10.6, p. 169, and §10.10, solution to Exercise 10.4, (10.27) and its special
cases, pp. 173–174 (not read; unverified), for the mutual information $H_2(p_0 + p_?/2) - p_?$ in
bits, its value $1 - p_?$ when $p_0 = p_1$ and $H_2(p_0)$ when $p_? = 0$, and the one-bit capacity,
attained with no use of the confusion input; and §2.4, (2.36), p. 33 (not read; unverified), for
$H(X) \le \log|\mathcal{A}_X|$ with equality iff $X$ is uniform, which with (10.27) gives the
maximum at fixed confusion mass, its equality condition and the uniqueness of the
capacity-achieving law. -/
public theorem ternary_confusion_capacity :
    let W := fun (x : Option Bool) (y : Bool) => x.elim (1 / 2:ℝ) (fun z => if z = y then 1 else 0)
    let p := fun (s r : ℝ) (x : Option Bool) => x.elim s (fun z => if z then r else 1 - s - r)
    let H := fun f : Bool → ℝ => ∑ y, negMulLog (f y)
    let I := fun s r => H (fun y => ∑ x, p s r x * W x y) - ∑ x, p s r x * H (W x)
    (∀ s ∈ Set.Icc (0:ℝ) 1, (∀ r ∈ Set.Icc 0 (1 - s), I s r = binEntropy (r + s / 2) - s * log 2 ∧
      I s r ≤ (1 - s) * log 2 ∧ (I s r = (1 - s) * log 2 ↔ r = (1 - s) / 2)) ∧
      IsGreatest {v | ∃ r ∈ Set.Icc 0 (1 - s), v = I s r} ((1 - s) * log 2)) ∧
      (∀ s ∈ Set.Icc (0:ℝ) 1, ∀ r ∈ Set.Icc 0 (1 - s), I s r = log 2 ↔ s = 0 ∧ r = 1 / 2) := by
  intro W p H I
  have row x : H (W x) = if x=none then log 2 else 0 := by
    cases x with
    | none => simp [H,W,negMulLog_def]; ring
    | some x => cases x <;> simp [H,W,negMulLog_def]
  have info s r : I s r=binEntropy (r+s/2)-s*log 2 := by
    have out y : (∑ x, p s r x*W x y) = if y then r+s/2 else 1-(r+s/2) := by
      cases y <;> simp [Fintype.sum_option,p,W] <;> ring
    dsimp only [I,H]; simp_rw [out]; change _ - (∑ x, p s r x*H (W x)) = _
    simp_rw [row]; simp [p,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have ub s r : I s r ≤ (1-s)*log 2 := by rw [info]; linarith [binEntropy_le_log_two (p := r+s/2)]
  have iff s r : I s r=(1-s)*log 2 ↔ r=(1-s)/2 := by
    rw [info]; constructor
    · intro e
      have h := (binEntropy_eq_log_two.mp (show binEntropy (r+s/2)=log 2 by linarith)); linarith
    · intro e; rw [show r+s/2=2⁻¹ by linarith,binEntropy_two_inv]; ring
  refine ⟨fun s hs => ⟨fun r _ => ⟨info _ _,ub _ _,iff _ _⟩,? _⟩,?_⟩
  · refine ⟨⟨(1-s)/2,⟨by linarith [hs.2],by linarith [hs.2]⟩,(iff _ _).mpr rfl |>.symm⟩,?_⟩
    rintro _ ⟨r,_,rfl⟩; exact ub _ _
  · intro s hs r _; constructor
    · intro e; have le := ub s r; have z : s=0 := by
        by_contra h
        have pp := mul_pos (lt_of_le_of_ne hs.1 (Ne.symm h)) (log_pos one_lt_two); nlinarith
      refine ⟨z,?_⟩; have h := (iff s r).mp (by rw [e,z]; ring); rw [z] at h; linarith
    · rintro ⟨rfl,rfl⟩; rw [info]
      simpa only [zero_div,add_zero,zero_mul,sub_zero,one_div] using binEntropy_two_inv

end InformationTheory
