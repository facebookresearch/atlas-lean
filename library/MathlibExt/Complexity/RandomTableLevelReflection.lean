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

/-- **Parity pairs random truth tables with their reflected Fourier spectra.**
In dimension $2m+1$, multiplying a sign table by full parity permutes the truth tables
and sends the coefficient at each frequency to the coefficient at its complement. Thus
the mass on degrees strictly above $m$ is paired with one minus that mass. Under the
uniform choice of the entire table, the probability of high-degree mass at least $1/2$
is at least $1/2$, including any ties.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.35(b), p. 89, which asks about concentration of a random sign
table on degrees up to half its dimension. An exact distributional symmetry and the probability
bound in odd dimension are proved here; no even-dimensional conclusion is claimed. -/
theorem random_table_level_reflection (m : ℕ) :
    let n := 2*m+1
    let T := BoolCube n → Bool
    let c := fun (f : T) S => boolFourierCoeff n (fun x => cubeVal (f x)) S
    let high := fun f => ∑ S with m < S.card, c f S ^ 2
    (∃ e : T ≃ T, (∀ f S, c (e f) S = c f Sᶜ) ∧ ∀ f, high (e f) = 1-high f) ∧
      Fintype.card T ≤ 2 * (univ.filter (fun f : T => 1/2 ≤ high f)).card := by
  intro n T c high; classical
  let flip (f : T) (x : BoolCube n) := if cubeChi n univ x = 1 then f x else !(f x)
  have inv : Function.Involutive flip := by intro f; funext x; dsimp only [flip]; split_ifs <;> simp
  let e : T ≃ T := inv.toPerm
  have signed (f : T) x : cubeVal (e f x) = cubeVal (f x)*cubeChi n univ x := by
    change cubeVal (if cubeChi n univ x=1 then f x else !(f x))=_
    rcases mul_self_eq_one_iff.mp (cubeChi_mul_self n univ x) with h|h <;>
      cases z : f x <;> norm_num [h,z]
  have char (S : Finset (Fin n)) x : cubeChi n univ x * cubeChi n S x = cubeChi n Sᶜ x := by
    have h : cubeChi n Sᶜ x * cubeChi n S x = cubeChi n univ x :=
      prod_compl_mul_prod S (fun i => cubeVal (x i))
    rw [← h,mul_assoc,cubeChi_mul_self,mul_one]
  have coeff (f : T) S : c (e f) S = c f Sᶜ := by
    dsimp only [c]; rw [boolFourierCoeff_eq_expect,boolFourierCoeff_eq_expect]
    simp_rw [signed,mul_assoc,char]
  have part (f : T) : high (e f) = 1-high f := by
    have all : (∑ S,c f S^2) = 1 := by
      dsimp only [c]; rw [← expect_sq_eq_sum_boolFourierCoeff_sq]; simp [sq]
    have eq : (univ.filter (fun S : Finset (Fin n) => m<S.card)).sum (fun S => c f Sᶜ^2) =
        (univ.filter (fun S : Finset (Fin n) => ¬m<S.card)).sum (fun S => c f S^2) := by
      apply sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ) <;>
        simp [card_compl,n] <;> omega
    dsimp only [high]; simp_rw [coeff]; rw [eq,eq_sub_iff_add_eq,add_comm, ← all]
    exact sum_filter_add_sum_filter_not ..
  refine ⟨⟨e,coeff,part⟩,?_⟩
  let good (f : T) := 1/2 ≤ high f
  have count := card_le_card_of_injOn (s := univ.filter (fun f => ¬good f))
    (t := univ.filter good) e (fun f hf => by
      have bad : ¬1/2 ≤ high f := (mem_filter.mp hf).2
      apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; change 1/2 ≤ high (e f)
      rw [part]; linarith)
    e.injective.injOn
  have total := card_filter_add_card_filter_not (s := (univ : Finset T)) good
  simp only [card_univ] at total; change Fintype.card T ≤ 2*(univ.filter good).card; omega

end BooleanCube
