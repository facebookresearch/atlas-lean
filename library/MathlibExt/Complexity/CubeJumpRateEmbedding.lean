/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **A positive cube multiplier determines its independent jump rates, if they exist.**
Exclude identity jumps and normalize the empty-label multiplier to one. A time-one
independent-jump representation exists exactly when the inverse Walsh transform of the
logarithms is nonnegative off the identity. Its off-identity entries are the unique rates.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 1.27, p. 30, states the Fourier product formula for cube
convolution. The one-time inverse problem for independent continuous-time translation jumps is
proved here: a normalized positive multiplier profile has a unique nonnegative rate
representation exactly when the off-identity inverse Walsh transform of its logarithm is
nonnegative. -/
theorem cube_jump_rate_embedding {n : ℕ} (m : Finset (Fin n) → ℝ) (pos : ∀ S, 0 < m S)
    (norm : m ∅ = 1) :
    let e : BoolCube n := fun _ => true
    let q := fun d : BoolCube n => (∑ S,log (m S)*cubeChi n S d)/(2:ℝ)^n
    let fits := fun r : BoolCube n → ℝ => r e=0 ∧ (∀ d,0≤r d) ∧
      ∀ S,m S=exp (∑ d,r d*(cubeChi n S d-1))
    ((∃! r,fits r) ↔ ∀ d,d≠e → 0≤q d) ∧
      ∀ r,fits r → r=(fun d => if d=e then 0 else q d) := by
  classical
  intro e q fits
  let N := (2:ℝ)^n
  have np : 0<N := by dsimp [N]; positivity
  have chi S : cubeChi n S e=1 := by simp [cubeChi,e]
  have co S : (∑ d,q d*cubeChi n S d)=log (m S) := by
    let f := fun d => ∑ T,log (m T)*cubeChi n T d
    have v := boolFourierCoeff_sum_mul_cubeChi (fun T => log (m T)) S
    change boolFourierCoeff n f S=_ at v; rw [boolFourierCoeff_eq_sum_div_two_pow] at v
    dsimp only [q,f] at *; simp_rw [div_mul_eq_mul_div,←sum_div]; exact v
  have zero : (∑ d,q d)=0 := by have h := co ∅; simpa [norm] using h
  have sumq S : (∑ d,q d*(cubeChi n S d-1))=log (m S) := by
    simp_rw [mul_sub,mul_one,sum_sub_distrib,co,zero,sub_zero]
  have uniq r (fit : fits r) : r=fun d => if d=e then 0 else q d := by
    obtain ⟨unit,_,val⟩ := fit
    have logs S : log (m S)=∑ d,r d*(cubeChi n S d-1) := by rw [val,log_exp]
    funext z; by_cases ze : z=e
    · simpa [ze] using unit
    rw [ite_eq_right ze]; dsimp only [q]
    apply (eq_div_iff (pow_pos (by norm_num : (0:ℝ)<2) n).ne').mpr
    simp_rw [logs,sum_mul]; rw [sum_comm]; have cancel d : (∑ S : Finset (Fin n),
        r d*(cubeChi n S d-1)*cubeChi n S z)=if d=z then r d*N else 0 := by
      have expand S : r d*(cubeChi n S d-1)*cubeChi n S z=
          r d*(cubeChi n S d*cubeChi n S z-cubeChi n S e*cubeChi n S z) := by rw [chi]; ring
      simp_rw [expand,←mul_sum,sum_sub_distrib,sum_cubeChi_apply_mul_cubeChi_apply_eq_ite,
        ite_eq_right (Ne.symm ze),sub_zero]
      split_ifs <;> simp [N]
    simp_rw [cancel]; simp [N]
  refine ⟨⟨?_,?_⟩,uniq⟩
  · rintro ⟨r,fit,_⟩ d ne; have h := fit.2.1 d; rw [uniq r fit] at h; simpa [ne] using h
  · intro nonneg; let r := fun d => if d=e then 0 else q d
    refine ⟨r,⟨by simp [r],?_,?_⟩,fun y hy => uniq y hy⟩
    · intro d; by_cases l : d=e <;> simp [r,l,nonneg]
    · intro S; rw [←exp_log (pos S)]; congr 1; rw [←sumq]; apply sum_congr rfl; intro d _
      by_cases l : d=e <;> simp [r,l,chi]

end BooleanCube
