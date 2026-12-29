/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Matrix

/-- **Nonnegative level weights characterize geometric stability samples of real scores.**
Take $0<r<1$ and real numbers $d_j$ for $j=0,\dots,n$. These are the noise stabilities of a
real cube table at correlations $r^j$ exactly when $d_j=\sum_k w_k(r^j)^k$ for nonnegative
weights $w_0,\dots,w_n$. Weights satisfying these $n+1$ equations are unique. Every nonnegative
profile $(w_k)$ is the level-energy profile $W^k[f]=\sum_{|S|=k}\hat f(S)^2$ of some real
table $f$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, expresses noise stability using nonnegative level
energies. The converse synthesis for prescribed nonnegative energies and uniqueness from n+1
geometric samples are proved here for real scores, not sign-valued scores. -/
theorem geometric_stability_realization (n : ℕ) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (d : Fin (n + 1) → ℝ) :
    let W := fun (f : BoolCube n → ℝ) (k : Fin (n + 1)) =>
      ∑ S : Finset (Fin n) with S.card=k.val, boolFourierCoeff n f S^2
    let fits := fun w : Fin (n + 1) → ℝ => ∀ j : Fin (n + 1), d j=∑ k,w k*(r^j.val)^k.val
    ((∃ f : BoolCube n → ℝ, ∀ j : Fin (n + 1), boolNoiseStab (r^j.val) f=d j) ↔
      ∃ w, (∀ k,0≤w k) ∧ fits w) ∧ (∀ w v, fits w → fits v → w=v) ∧
      ∀ w : Fin (n + 1) → ℝ, (∀ k,0 ≤ w k) → ∃ f, W f=w := by
  classical
  intro W fits
  have repr (f : BoolCube n → ℝ) (ρ : ℝ) :
      boolNoiseStab ρ f = ∑ k : Fin (n + 1), W f k * ρ^k.val := by
    rw [boolNoiseStab_eq_sum]; dsimp only [W]; simp_rw [sum_filter,sum_mul]; rw [sum_comm]
    apply sum_congr rfl; intro S _
    let k : Fin (n + 1) := ⟨S.card,Nat.lt_succ_of_le (by simpa using S.card_le_univ)⟩
    rw [sum_eq_single k]
    · simp [k,mul_comm]
    · intro a _ ne; have h : S.card ≠ a.val := fun e => ne (Fin.ext e.symm); simp [h]
    · simp
  have realize (w : Fin (n + 1) → ℝ) (hw : ∀ k,0 ≤ w k) : ∃ f, W f=w := by
    have ex (k : Fin (n + 1)) : ∃ S : Finset (Fin n), S.card=k.val := by
      obtain ⟨S,_,hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k.val)
        (by simpa using Nat.le_of_lt_succ k.isLt)
      exact ⟨S,hS⟩
    choose a ha using ex
    let k := fun S : Finset (Fin n) =>
      (⟨S.card,Nat.lt_succ_of_le (by simpa using S.card_le_univ)⟩ : Fin (n + 1))
    let c := fun S => if S=a (k S) then Real.sqrt (w (k S)) else 0
    let f := fun x => ∑ S,c S*cubeChi n S x
    have cf S : boolFourierCoeff n f S=c S := boolFourierCoeff_sum_mul_cubeChi _ _
    refine ⟨f,funext fun j => ?_⟩; dsimp only [W]; simp_rw [cf]; rw [sum_eq_single (a j)]
    · have kj : k (a j)=j := Fin.ext (ha j); simp [c,kj,Real.sq_sqrt (hw j)]
    · intro S hs ne; have kj : k S=j := Fin.ext (mem_filter.mp hs).2; simp [c,kj,ne]
    · simp [ha]
  refine ⟨⟨?_,?_⟩,?_,realize⟩
  · rintro ⟨f,h⟩; refine ⟨W f,fun k => sum_nonneg fun S _ => sq_nonneg _,?_⟩
    intro j; rw [←h j,repr]
  · rintro ⟨w,hw,h⟩; obtain ⟨f,he⟩ := realize w hw
    exact ⟨f,fun j => by rw [repr,he,h j]⟩
  · intro w v hw hv
    have inj : Function.Injective (fun j : Fin (n + 1) => r^j.val) := fun _ _ h =>
      Fin.ext (pow_right_injective₀ hr.1 hr.2.ne h)
    have zero := eq_zero_of_forall_index_sum_mul_pow_eq_zero (v := fun i => w i-v i) inj
      (fun j => by simp_rw [sub_mul,sum_sub_distrib,←hw j,←hv j,sub_self])
    funext j; exact sub_eq_zero.mp (congrFun zero j)

end BooleanCube
