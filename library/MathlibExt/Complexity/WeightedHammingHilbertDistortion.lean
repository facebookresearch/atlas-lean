/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Weighted cube distortion into Euclidean spaces is governed by every coordinate subset.**
Let $w_i>0$ and $D\ge1$. Use weighted Hamming distance and the ordinary Euclidean distance
in a finite-dimensional target. A noncontracting embedding with expansion at most $D$
exists exactly when $(\sum_{i\in S}w_i)^2\le D^2\sum_{i\in S}w_i^2$ for every $S$.
The diagonal map with coordinate scales $Dw_i/2$ achieves each feasible distortion.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.53, pp. 65–66, asks for the optimal Euclidean distortion √n
of the ordinary Hamming cube. The subsetwise criterion for arbitrary positive edge lengths, the
corresponding diagonal embedding and its necessity in every finite Euclidean dimension are
proved here. -/
theorem weighted_hamming_hilbert_distortion {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (D : ℝ) (hD : 1 ≤ D) :
    let d := fun x y : BoolCube n => ∑ i : Fin n with x i≠y i,w i
    let fits := fun (m : ℕ) (F : BoolCube n → Fin m → ℝ) => 1 ≤ D ∧ ∀ x y,
      d x y^2 ≤ (∑ j,(F x j-F y j)^2) ∧ (∑ j,(F x j-F y j)^2) ≤ D^2*d x y^2
    ((∃ m F,fits m F) ↔ ∀ S : Finset (Fin n),(∑ i∈S,w i)^2 ≤ D^2*∑ i∈S,w i^2) ∧
      ((∃ m F,fits m F) → fits n (fun x i => D*w i*cubeVal (x i)/2)) := by
  classical
  intro d fits
  let _ : Nonempty (BoolCube n) := ⟨fun _ => true⟩
  let z := fun (S : Finset (Fin n)) (i : Fin n) => decide (i∉S)
  have distance x S : d x (cubeMul x (z S))=∑ i∈S,w i := by
    dsimp only [d]; congr 1; ext i; by_cases e : i∈S <;> cases b : x i <;> simp [e,b,cubeMul,z]
  let V := fun (g : BoolCube n → ℝ) (S : Finset (Fin n)) => 𝔼 x,(g x-g (cubeMul x (z S)))^2
  have form g S : V g S=∑ T : Finset (Fin n), (1-cubeChi n T (z S))^2*boolFourierCoeff n g T^2 := by
    have cf T : boolFourierCoeff n (fun x => g (cubeMul x (z S))) T=
        boolFourierCoeff n g T*cubeChi n T (z S) := by
      rw [boolFourierCoeff_eq_expect,
        ←expect_comp_cubeMul (fun x => g (cubeMul x (z S))*cubeChi n T x) (z S)]
      simp_rw [cubeMul_cubeMul_self,cubeChi_cubeMul,←mul_assoc,←expect_mul,
        ←boolFourierCoeff_eq_expect]
    dsimp only [V]; rw [expect_sq_eq_sum_boolFourierCoeff_sq]; apply sum_congr rfl
    intro T _; rw [boolFourierCoeff_sub,cf]; ring
  have sing i T : cubeChi n T (z {i})=if i∈T then -1 else 1 := by
    dsimp only [cubeChi]
    have e j : cubeVal (z {i} j)=if j=i then -1 else 1 := by
      by_cases h : j=i <;> simp [z,h]
    simp_rw [e]; rw [prod_ite_eq']
  have edge g S : V g S ≤ ∑ i∈S,V g {i} := by
    simp_rw [form,sing]; rw [sum_comm]; apply sum_le_sum; intro T _; rw [←sum_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    by_cases share : ∃ i∈S,i∈T
    · obtain ⟨i,hi,hit⟩ := share
      have h := single_le_sum (f := fun j => (1-(if j∈T then (-1:ℝ) else 1))^2)
        (fun _ _ => sq_nonneg _) hi
      rw [ite_eq_left hit] at h
      rcases cubeChi_eq_one_or_neg_one T (z S) with e|e <;> rw [e] <;> linarith only [h]
    · have one : cubeChi n T (z S)=1 := prod_eq_one fun i hi => by
        have miss : i∉S := fun hs => share ⟨i,hs,hi⟩; simp [z,miss]
      rw [one]; simp [sum_nonneg fun _ _ => sq_nonneg _]
  have need m F (h : fits m F) S : (∑ i∈S,w i)^2 ≤ D^2*∑ i∈S,w i^2 := by
    have bounds T := fun x => h.2 x (cubeMul x (z T))
    have lo T : (∑ i∈T,w i)^2 ≤ ∑ j,V (fun x => F x j) T := by
      rw [←expect_sum_comm,←Fintype.expect_const (ι := BoolCube n) ((∑ i∈T,w i)^2)]
      apply expect_le_expect
      intro x _; simpa only [distance] using (bounds T x).1
    have up i : (∑ j,V (fun x => F x j) {i}) ≤ D^2*w i^2 := by
      change (∑ j,𝔼 x,(F x j-F (cubeMul x (z {i})) j)^2) ≤ _
      rw [←expect_sum_comm,←Fintype.expect_const (ι := BoolCube n) (D^2*w i^2)]
      apply expect_le_expect
      intro x _; simpa only [distance,sum_singleton] using (bounds {i} x).2
    calc _ ≤ _ := lo S
         _ ≤ ∑ j,∑ i∈S,V (fun x => F x j) {i} := sum_le_sum fun j _ => edge _ _
         _ = _ := sum_comm
         _ ≤ _ := by rw [mul_sum]; exact sum_le_sum fun i _ => up i
  have suff (h : ∀ S : Finset (Fin n),(∑ i∈S,w i)^2 ≤ D^2*∑ i∈S,w i^2) :
      fits n (fun x i => D*w i*cubeVal (x i)/2) := by
    refine ⟨hD,?_⟩; intro x y; let S := univ.filter fun i => x i≠y i
    have e i : (D*w i*cubeVal (x i)/2-D*w i*cubeVal (y i)/2)^2=
        if x i≠y i then D^2*w i^2 else 0 := by cases x i <;> cases y i <;> norm_num <;> ring
    simp_rw [e,←sum_filter,←mul_sum]
    exact ⟨h S,mul_le_mul_of_nonneg_left
       (sum_sq_le_sq_sum_of_nonneg (fun i _ => (hw i).le)) (sq_nonneg _)⟩
  exact ⟨⟨fun ⟨m,F,h⟩ => need m F h,fun h => ⟨n,_,suff h⟩⟩,
    fun ⟨m,F,h⟩ => suff (need m F h)⟩

end BooleanCube
