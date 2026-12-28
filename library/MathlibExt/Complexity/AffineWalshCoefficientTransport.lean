/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Coordinatewise affine substitutions transport multilinear coefficients by subset sums.**
In each monomial substitute $x_i=m_i+s_i z_i$. Its contribution at a subset $T$ consists
of the scales on $T$ and the shifts on the omitted indices. This transformation composes
with a second substitution by the affine law, and is invertible when every scale is nonzero.
The statement uses real coordinates and permits zero shifts.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.39, p. 220, introduces the centered and standardized
one-bit basis for a common Bernoulli bias. The subset-sum coordinate change for arbitrary shifts
and scales, its composition rule and the inverse transport for nonzero scales are proved here
for real multiaffine coefficient tables. -/
theorem affine_walsh_coefficient_transport {n : ℕ} (c : Finset (Fin n) → ℝ) (m s : Fin n → ℝ) :
    let val := fun (d : Finset (Fin n) → ℝ) (z : Fin n → ℝ) => ∑ S,d S*∏ i∈S,z i
    let tr := fun (d : Finset (Fin n) → ℝ) (a b : Fin n → ℝ) (T : Finset (Fin n)) =>
      ∑ S : Finset (Fin n) with T⊆S,d S*(∏ i∈T,b i)*∏ i∈S \ T,a i
    (∀ z,val (tr c m s) z=val c (fun i => m i+s i*z i)) ∧
      (∀ a b : Fin n → ℝ,tr (tr c m s) a b=tr c (fun i => m i+s i*a i) (fun i => s i*b i)) ∧
      ((∀ i,s i≠0) → tr (tr c m s) (fun i => -m i/s i) (fun i => (s i)⁻¹)=c) := by
  classical
  intro val tr
  have calcVal d a b z : val (tr d a b) z=val d (fun i => a i+b i*z i) := by
    dsimp only [val,tr]; simp_rw [sum_filter,sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro S _
    rw [show (∏ i∈S,(a i+b i*z i))=∑ T∈S.powerset,(∏ i∈T,b i*z i)*∏ i∈S \ T,a i from by
      simpa only [add_comm (a _)] using prod_add (fun i => b i*z i) a S]
    rw [mul_sum]; rw [←sum_filter_of_ne (s := univ) (p := fun T => T⊆S)];
    · have e : (univ.filter fun T => T⊆S)=S.powerset := by ext; simp
      rw [e]; apply sum_congr rfl; intro T ht
      rw [ite_eq_left (mem_powerset.mp ht),prod_mul_distrib]; ring
    · intro T _ h; by_contra sub; exact h (by simp [sub])
  have uniq (d e : Finset (Fin n) → ℝ) (eq : ∀ z,val d z=val e z) : d=e := by
    have on : (fun x : BoolCube n => ∑ S,d S*cubeChi n S x)=fun x => ∑ S,e S*cubeChi n S x :=
      funext fun x => eq (fun i => cubeVal (x i))
    funext S; have h := congrArg (fun f => boolFourierCoeff n f S) on
    simpa only [boolFourierCoeff_sum_mul_cubeChi] using h
  refine ⟨calcVal c m s,?_,?_⟩
  · intro a b; apply uniq; intro z; simp_rw [calcVal]; congr 1; funext i; ring
  · intro nz; apply uniq; intro z; simp_rw [calcVal]; congr 1; funext i; field_simp [nz i]; ring

end BooleanCube
