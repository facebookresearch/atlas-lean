/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace InformationTheory
open Finset

/-- **Dropping one bit is optimal for mean Hamming distortion on a fair binary cube.**
With $k$ message bits and $k+1$ uniform source bits, every code incurs at least $2^k$
symbol errors in total across the cube, or half an error per word on average. Equality
requires exactly $2^k$ words to be reconstructed unchanged and every other word to be
reconstructed at distance one. These conditions are also sufficient. Dropping the first
bit and replacing it by zero attains the bound.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise V.1, p. 545, asks for a ten-bit construction with 512 codewords
and per-letter distortion $1/20$. The converse and equality cases for all positive word
lengths are proved here for deterministic encoders and decoders.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem half_cube_distortion_optimum (k : ℕ) :
    let M := Fin k → Bool
    let X := Bool × M
    let dist := fun x y : X => (if x.1 = y.1 then 0 else 1) + hammingDist x.2 y.2
    let cost := fun (f : X → M) (g : M → X) => ∑ x, dist x (g (f x))
    cost Prod.snd (fun m => (false,m)) = 2^k ∧
      ∀ (f : X → M) (g : M → X), 2^k ≤ cost f g ∧
        (cost f g = 2^k ↔ (univ.filter fun x => g (f x) = x).card = 2^k ∧
          ∀ x, g (f x) ≠ x → dist x (g (f x)) = 1) := by
  classical
  intro M X dist cost
  have cm : Fintype.card M = 2^k := by simp [M]
  have cx : Fintype.card X = 2*2^k := by simp [X,cm]
  have zero (x y : X) : dist x y = 0 ↔ x=y := by
    rcases x with ⟨b,u⟩; rcases y with ⟨a,v⟩
    change ((if b=a then 0 else 1) + hammingDist u v = 0) ↔ (b,u)=(a,v)
    by_cases h : b=a <;> simp [h,Prod.mk.injEq]
  constructor
  · dsimp only [cost]; rw [Fintype.sum_prod_type,Fintype.sum_bool]; simp [dist,cm]
  · intro f g; let S := univ.filter fun x => g (f x) = x
    let d := fun x => dist x (g (f x))
    let e := fun x => if g (f x) = x then 0 else (1:ℕ)
    have se : S.card ≤ 2^k := by
      rw [←cm]; exact (card_le_card_of_injOn f (t := univ) (fun _ _ => mem_univ _) (by
        intro i hi j hj eq
        exact (mem_filter.mp hi).2.symm.trans
          ((congrArg g eq).trans (mem_filter.mp hj).2))).trans_eq card_univ
    have sumE : ∑ x,e x = 2*2^k-S.card := by
      have det x : e x = if x ∈ Sᶜ then 1 else 0 := by simp [e,S]
      simp_rw [det]; rw [sum_boole]
      have eq : (univ.filter fun x : X => x ∈ Sᶜ) = Sᶜ := by ext; simp
      rw [eq,card_compl,cx]; rfl
    have pt x : e x ≤ d x := by
      by_cases h : g (f x) = x
      · simp [e,h]
      · simp only [e,ite_eq_right h]; exact Nat.pos_of_ne_zero (fun eq => h ((zero _ _).mp eq).symm)
    have bd : ∑ x,e x ≤ cost f g := sum_le_sum (fun x _ => pt x)
    rw [sumE] at bd; refine ⟨by omega, ⟨?_,?_⟩⟩
    · intro best; have full : S.card = 2^k := by omega
      refine ⟨full,?_⟩; intro x miss
      have eq : ∑ i,e i = ∑ i,d i := by change _ = cost f g; rw [sumE]; omega
      have cell := (sum_eq_sum_iff_of_le (fun i _ => pt i)).mp eq x (mem_univ _)
      simpa only [e,ite_eq_right miss] using cell.symm
    · rintro ⟨full,h⟩
      have eq x : d x = e x := by
        by_cases hit : g (f x) = x
        · simp only [e,ite_eq_left hit]; exact (zero _ _).mpr hit.symm
        · exact (h x hit).trans (ite_eq_right hit).symm
      change ∑ x,d x = _; simp_rw [eq]; rw [sumE]; change S.card = _ at full; omega

end InformationTheory
