/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset

/-- **Endpoint derivatives of cube stability identify all Fourier level energies.**
The derivative of order $k$ at correlation one is the energy sum weighted by the falling
factorial $d(d-1)\cdots(d-k+1)$ of frequency degree $d$. At zero it is $k!$ times the
energy on level $k$. Two real tables on the same cube have identical endpoint derivatives
through order $n$ at one exactly when all their level energies agree.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.18, p. 62, asks for the first noise derivative at perfect
correlation; Theorem 2.49, p. 56, gives the stability polynomial. The all-orders
factorial-moment formula and recovery of every level energy from the endpoint derivatives at one
are proved here for arbitrary real cube scores. -/
theorem noise_stability_factorial_moments {n : ℕ} (f g : BoolCube n → ℝ) :
    let W := fun (h : BoolCube n → ℝ) (d : ℕ) =>
      ∑ S : Finset (Fin n) with S.card=d, boolFourierCoeff n h S^2
    let jet := fun (h : BoolCube n → ℝ) (k : ℕ) (r : ℝ) =>
      iteratedDeriv k (fun t => boolNoiseStab t h) r
    (∀ k,jet f k 1=
      ∑ S : Finset (Fin n), (S.card.descFactorial k:ℝ)*boolFourierCoeff n f S^2) ∧
      (∀ k,jet f k 0=k.factorial*W f k) ∧
      ((∀ k≤n,jet f k 1=jet g k 1) ↔ ∀ k≤n,W f k=W g k) := by
  classical
  intro W jet
  have formula h k r : jet h k r=
      ∑ S : Finset (Fin n), ((S.card.descFactorial k:ℝ)*r^(S.card-k))*boolFourierCoeff n h S^2 := by
    dsimp only [jet]; simp_rw [boolNoiseStab_eq_sum]
    rw [iteratedDeriv_fun_sum (fun i _ => by fun_prop)]
    simp_rw [iteratedDeriv_mul_const_field,iteratedDeriv_pow]
  have one h k : jet h k 1=
      ∑ S : Finset (Fin n), (S.card.descFactorial k:ℝ)*boolFourierCoeff n h S^2 := by simp [formula]
  have byLevel h k : jet h k 1=∑ j : Fin (n+1), (j.val.descFactorial k:ℝ)*W h j.val := by
    rw [one]; dsimp only [W]; simp_rw [sum_filter,mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro S _
    let j : Fin (n+1) := ⟨S.card,Nat.lt_succ_of_le (by simpa using S.card_le_univ)⟩
    rw [sum_eq_single j]
    · simp [j]
    · intro a _ ne; have hh : S.card≠a.val := fun e => ne (Fin.ext e.symm); simp [hh]
    · simp
  refine ⟨one f,?_,?_⟩
  · intro k; dsimp only [jet,W]; simp_rw [boolNoiseStab_eq_sum]
    rw [iteratedDeriv_fun_sum (fun i _ => by fun_prop)]
    simp_rw [iteratedDeriv_mul_const_field,iteratedDeriv_fun_pow_zero]
    rw [sum_filter,mul_sum]; apply sum_congr rfl
    intro S _; by_cases eq : S.card=k <;> simp [eq,Ne.symm]
  · constructor
    · intro eq k hk
      have all (d : ℕ) : ∀ j : Fin (n+1), n-j.val=d → W f j.val=W g j.val := by
        induction d using Nat.strongRecOn with
        | ind d ih =>
          intro j depth; have h := eq j.val (by omega); simp_rw [byLevel] at h
          let F := fun i : Fin (n+1) => (i.val.descFactorial j.val:ℝ)*W f i.val
          let G := fun i : Fin (n+1) => (i.val.descFactorial j.val:ℝ)*W g i.val
          have off i (hi : i∈univ.erase j) : F i=G i := by
            have ne := ne_of_mem_erase hi
            rcases lt_or_gt_of_ne ne with l|l
            · simp [F,G,Nat.descFactorial_of_lt (show i.val<j.val from l)]
            · dsimp [F,G]; rw [ih (n-i.val) (by omega) i rfl]
          change (∑ i,F i)=∑ i,G i at h
          rw [←sum_erase_add _ F (mem_univ j),←sum_erase_add _ G (mem_univ j),
            sum_congr rfl off] at h
          have diagonal := add_left_cancel h; dsimp only [F,G] at diagonal
          rw [Nat.descFactorial_self] at diagonal; exact mul_left_cancel₀ (by positivity) diagonal
      exact all (n-k) ⟨k,by omega⟩ rfl
    · intro eq k _; rw [byLevel,byLevel]; exact sum_congr rfl fun i _ => by rw [eq i.val (by omega)]

end BooleanCube
