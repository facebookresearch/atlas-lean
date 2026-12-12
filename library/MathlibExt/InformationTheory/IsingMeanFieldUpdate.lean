/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **A single Ising mean-field update has a unique logistic optimum.**
On a finite site set take real fields $b_i$ and symmetric real interactions $A_{ij}$ with zero
diagonal. Use zero-one spins and the product-law objective $F(p)=p^TAp+b^Tp+\sum_i h(p_i)$,
where $h$ is binary entropy in nats. Fix all but coordinate $i$ of the Bernoulli biases. On
the closed unit interval the unique maximizing new bias is $1/(1+e^{-s})$, with
$s=b_i+2\sum_j A_{ij}p_j$. Any global maximum on the bias cube therefore satisfies all
one-coordinate equations.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §4.4, Example 4.1, pp. 75–76, for the product-law objective and the
mean-field equations. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem ising_mean_field_update {J : Type*} [Fintype J] [DecidableEq J]
    (A : J → J → ℝ) (asym : ∀ i j, A i j = A j i) (ad : ∀ i, A i i = 0) (b p : J → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    let F := fun u : J → ℝ => (∑ i, ∑ j, A i j*u i*u j)+(∑ i, b i*u i)+∑ i, binEntropy (u i)
    let best := fun i => sigmoid (b i+2*∑ j, A i j*p j)
    (∀ i t, t ∈ Set.Icc (0 : ℝ) 1 → F (Function.update p i t) ≤ F (Function.update p i (best i)) ∧
      (F (Function.update p i t) = F (Function.update p i (best i)) ↔ t=best i)) ∧
      ((∀ u, (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) → F u ≤ F p) → ∀ i, p i=best i) := by
  classical
  intro F best
  have scalar (s : ℝ) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      t*s+binEntropy t ≤ sigmoid s*s+binEntropy (sigmoid s) ∧
      (t*s+binEntropy t = sigmoid s*s+binEntropy (sigmoid s) ↔ t=sigmoid s) := by
    let q := sigmoid s
    have q0 : 0 < q := sigmoid_pos _; have q1 : q<1 := sigmoid_lt_one _
    have odds : (1-q)/q=exp (-s) := by dsimp [q,sigmoid_def]; field_simp; ring
    have zero : log (1-q)-log q = -s := by
      rw [← log_div (sub_ne_zero.mpr q1.ne') q0.ne',odds,log_exp]
    have der := (hasDerivAt_binEntropy q0.ne' q1.ne).add ((hasDerivAt_id q).mul_const s)
    let G := fun x => binEntropy x+x*s
    have strict : StrictConcaveOn ℝ (Set.Icc 0 1) G := by
      apply StrictConcaveOn.add_concaveOn strictConcave_binEntropy
      refine ⟨convex_Icc _ _,?_⟩; intro x hx y hy a b ha hb hab
      simp only [smul_eq_mul]; ring_nf; rfl
    have max : IsMaxOn G (Set.Icc 0 1) q := by
      have hd : HasDerivAt G 0 q := by change HasDerivAt G _ q at der; simpa [zero] using der
      intro x hx; change G x ≤ G q; rcases lt_trichotomy x q with lt | rfl | lt
      · have h := strict.concaveOn.le_slope_of_hasDerivAt hx ⟨q0.le,q1.le⟩ lt hd
        rw [slope_def_field,le_div_iff₀ (sub_pos.mpr lt)] at h; linarith
      · rfl
      · have h := strict.concaveOn.slope_le_of_hasDerivAt ⟨q0.le,q1.le⟩ hx lt hd
        rw [slope_def_field,div_le_iff₀ (sub_pos.mpr lt)] at h; linarith
    have le : G t ≤ G q := max ht
    have iff : G t=G q ↔ t=q := by
      refine ⟨fun e => ?_,fun e => e ▸ rfl⟩; by_contra ne
      have lt := strict.2 ht (show q ∈ Set.Icc 0 1 from ⟨q0.le,q1.le⟩) ne
        (show 0<(1/2:ℝ) by norm_num) (show 0<(1/2:ℝ) by norm_num) (by norm_num)
      have mid : (1/2:ℝ) • t+(1/2:ℝ) • q ∈ Set.Icc 0 1 :=
        (convex_Icc _ _) ht ⟨q0.le,q1.le⟩ (by norm_num) (by norm_num) (by norm_num)
      have top : G ((1/2:ℝ) • t+(1/2:ℝ) • q) ≤ G q := max mid
      simp only [smul_eq_mul,e] at lt top; linarith
    simpa only [G,q,add_comm (binEntropy _)] using And.intro le iff
  have step i t : F (Function.update p i t)-F p =
      (t-p i)*(b i+2*∑ j, A i j*p j)+(binEntropy t-binEntropy (p i)) := by
    let d := fun j => if j=i then t-p i else 0
    have upd j : Function.update p i t j = p j+d j := by by_cases h : j=i <;> simp [h,d]
    have quad j k : A j k*(p j+d j)*(p k+d k) = A j k*p j*p k +
        (A j k*p k)*d j+(A j k*p j)*d k+A j k*d j*d k := by ring
    have h j : binEntropy (Function.update p i t j) =
        binEntropy (p j)+(if j=i then binEntropy t-binEntropy (p i) else 0) := by
      by_cases e : j=i <;> simp [e]
    dsimp only [F]; simp_rw [h,upd,quad,mul_add,sum_add_distrib]; dsimp only [d]
    simp only [mul_ite,mul_zero,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,ad]
    simp_rw [← sum_mul,asym _ i]
    have cross : (∑ j, ∑ k, if j=i then A j k*p k*(t-p i) else 0) =
        (∑ k, A i k*p k)*(t-p i) := by rw [sum_comm]; simp [sum_mul]
    rw [cross]; ring
  have bestAt i t (ht : t ∈ Set.Icc (0 : ℝ) 1) := scalar (b i+2*∑ j, A i j*p j) t ht
  have result i t (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      F (Function.update p i t) ≤ F (Function.update p i (best i)) ∧
      (F (Function.update p i t) = F (Function.update p i (best i)) ↔ t=best i) := by
    have a := step i t; have z := step i (best i); have h := bestAt i t ht
    change _ ≤ best i*_+binEntropy (best i) ∧ (_ = best i*_+binEntropy (best i) ↔ _) at h
    constructor
    · linarith [h.1]
    · exact ⟨fun e => h.2.mp (by linarith),fun e => e ▸ rfl⟩
  refine ⟨result,?_⟩; intro H i
  have ok j : Function.update p i (best i) j ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases e : j=i <;> simp [e,hp,(sigmoid_pos _).le,(sigmoid_lt_one _).le,best]
  have hh := result i (p i) (hp i); rw [Function.update_eq_self] at hh
  exact hh.2.mp (hh.1.antisymm (H _ ok))

end InformationTheory
