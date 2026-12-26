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

/-- **Balanced disjoint-block composition factors each signed Walsh coefficient.**
For a real outer score on $m$ bits, feed its $i$-th bit a balanced Boolean function on a
separate $n$-bit block. At block-frequency tuple $(T_i)$, only the outer coefficient labeled
by $\{i:T_i\ne\varnothing\}$ contributes. Its multiplier is the product of the signed inner
coefficients at the nonempty $T_i$. In particular this gives the full support criterion.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.6, p. 44, composes majority on disjoint input blocks. The
signed coefficient formula for an arbitrary real outer table and arbitrary balanced sign-valued
inner tables, identifying precisely which outer label survives for each block frequency tuple,
is proved here. -/
theorem balanced_block_walsh_composition {m n : ℕ} (f : BoolCube m → ℝ)
    (g : Fin m → BoolCube n → Bool) (balanced : ∀ i, (𝔼 x, cubeVal (g i x)) = 0) :
    let c := fun i => boolFourierCoeff n (fun x => cubeVal (g i x))
    let H := fun (T : Fin m → Finset (Fin n)) => 𝔼 x : Fin m → BoolCube n,
      f (fun i => g i (x i))*(∏ i,cubeChi n (T i) (x i))
    let active := fun (T : Fin m → Finset (Fin n)) => univ.filter (fun i => T i≠∅)
    ∀ T,H T=boolFourierCoeff m f (active T)*(∏ i∈active T,c i (T i)) ∧
      (H T≠0 ↔ boolFourierCoeff m f (active T)≠0 ∧ ∀ i∈active T,c i (T i)≠0) := by
  classical
  intro c H active T
  have independent (h : Fin m → BoolCube n → ℝ) :
      (𝔼 x : Fin m → BoolCube n,∏ i,h i (x i))=∏ i,𝔼 y,h i y := by
    simp_rw [Fintype.expect_eq_sum_div_card,prod_div_distrib,Fintype.prod_sum]; simp
  let term := fun (S : Finset (Fin m)) i y => (if i∈S then cubeVal (g i y) else 1)*cubeChi n (T i) y
  have cond S i : (𝔼 y,term S i y)=if i∈S then c i (T i) else if T i=∅ then 1 else 0 := by
    dsimp only [term]; by_cases e : i∈S
    · simp only [ite_eq_left e]; exact (boolFourierCoeff_eq_expect ..).symm
    · simp only [ite_eq_right e,one_mul]; rw [expect_eq_sum_div_two_pow,sum_cubeChi_eq_ite]
      by_cases hT : T i = ∅ <;> simp [hT]
  have zero i : c i ∅=0 := (expect_eq_boolFourierCoeff_empty _).symm.trans (balanced i)
  have row S : (∏ i,𝔼 y,term S i y)=if S=active T then ∏ i∈S,c i (T i) else 0 := by
    simp_rw [cond]; split_ifs with e
    · subst S; rw [←Fintype.prod_ite_mem (active T) (fun i => c i (T i))]
      apply prod_congr rfl; intro i _
      by_cases h : T i = ∅
      · simp [active, h]
      · have hn := Finset.nonempty_iff_ne_empty.mpr h
        simp [active, hn]
    · obtain ⟨i,mis⟩ : ∃ i,¬(i∈S ↔ i∈active T) := by by_contra! h; exact e (ext h)
      apply prod_eq_zero (mem_univ i); by_cases l : i∈S <;> by_cases r : T i=∅ <;> simp_all [active]
  have value : H T=boolFourierCoeff m f (active T)*(∏ i∈active T,c i (T i)) := by
    have expand (x : Fin m → BoolCube n) : f (fun i => g i (x i))*(∏ i,cubeChi n (T i) (x i))=
        ∑ S : Finset (Fin m),boolFourierCoeff m f S*∏ i,term S i (x i) := by
      rw [←sum_boolFourierCoeff_mul_cubeChi f (fun i => g i (x i)),sum_mul]
      apply sum_congr rfl; intro S _
      rw [mul_assoc]; dsimp only [term]; rw [prod_mul_distrib]; simp [cubeChi]
    dsimp only [H]
    simp_rw [expand,expect_sum_comm,←mul_expect,independent,row,mul_ite,mul_zero]; simp
  exact ⟨value,by rw [value,mul_ne_zero_iff,prod_ne_zero_iff]⟩

end BooleanCube
