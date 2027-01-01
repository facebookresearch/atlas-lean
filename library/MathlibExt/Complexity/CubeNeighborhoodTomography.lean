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

/-- **In dimension at least two, radius-one and radius-two totals reconstruct a cube table.** Let
$n\ge2$. For a table $f$ on the $n$-cube let $B$ sum it on the closed Hamming ball of radius one and
$C$ on the closed ball of radius two. Then $(n-1)f=B(Bf)-2Cf$. Thus the two ball-total tables
determine $f$ without a positivity or regularity assumption. The kernel of $B$ consists precisely of
tables supported in Fourier degree $(n+1)/2$. Consequently, for $n\ge2$, $B$ alone is injective in
even dimensions; in odd dimensions each character of that degree is invisible to it.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.4, p. 61, defines Hamming balls. The reconstruction and
nullspace results for successive ball totals are proved here. -/
theorem cube_neighborhood_tomography (n : ℕ) (hn : 2 ≤ n) :
    let A := fun (f : BoolCube n → ℝ) x => ∑ i,f (flipCoord x i)
    let B := fun f x => f x+A f x
    let C := fun f x => B f x+(∑ i,∑ j with i≠j,f (flipCoord (flipCoord x i) j))/2
    (∀ f x,B (B f) x-2*C f x=((n:ℝ)-1)*f x) ∧ Function.Injective (fun f => (B f,C f)) ∧
      (∀ f g,B f=B g ↔ ∀ S : Finset (Fin n),2*S.card≠n+1 →
        boolFourierCoeff n f S=boolFourierCoeff n g S) ∧
      (Even n → Function.Injective B) ∧ ∀ S : Finset (Fin n),2*S.card=n+1 → B (cubeChi n S)=0 := by
  classical
  intro A B C
  have identity f x : B (B f) x-2*C f x=((n:ℝ)-1)*f x := by
    let t := fun i j : Fin n => f (flipCoord (flipCoord x i) j)
    have each i : (∑ j,t i j)=(∑ j with i≠j,t i j)+f x := by
      have eq : univ.filter (fun j : Fin n => i≠j)=univ.erase i := by ext j; simp [ne_comm]
      rw [eq,←sum_erase_add _ (t i) (mem_univ i)]; congr 1
      exact congrArg f (flipCoord_involutive i x)
    dsimp only [B,C,A]; simp only [sum_add_distrib]
    change (f x+_)+(_+∑ i,∑ j,t i j)-2*((f x+_)+(∑ i,∑ j with i≠j,t i j)/2)=_
    simp_rw [each,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]; ring
  have coeff f S : boolFourierCoeff n (B f) S=(1+(n:ℝ)-2*S.card)*boolFourierCoeff n f S := by
    have decomp : B f=fun x => f x+∑ i,f (flipCoord x i) := rfl
    rw [decomp,boolFourierCoeff_add]
    have sum : boolFourierCoeff n (fun x => ∑ i,f (flipCoord x i)) S=
        ∑ i,boolFourierCoeff n (fun x => f (flipCoord x i)) S := by
      simp only [boolFourierCoeff_eq_sum_div_two_pow,sum_mul,←sum_div]; rw [sum_comm]
    rw [sum]; simp_rw [boolFourierCoeff_comp_flipCoord]
    let z := boolFourierCoeff n f S
    have v i : (if i∈S then -z else z)=z-(if i∈S then 2*z else 0) := by split_ifs <;> ring
    change z+(∑ i,(if i∈S then -z else z))=_; simp_rw [v,sum_sub_distrib,←sum_filter]; simp [z]
    ring
  have ker f g : B f=B g ↔ ∀ S : Finset (Fin n),
    2*S.card≠n+1 → boolFourierCoeff n f S=boolFourierCoeff n g S := by
    constructor
    · intro eq S h; have d : (1+(n:ℝ)-2*S.card)≠0 := by
        intro z; apply h; exact_mod_cast (show 2*(S.card:ℝ)=n+1 by linarith only [z])
      apply mul_left_cancel₀ d; rw [←coeff,←coeff,eq]
    · intro e; apply boolFourierCoeff_injective; funext S; rw [coeff,coeff]
      by_cases h : 2*S.card=n+1
      · have z : 2*(S.card:ℝ)=n+1 := by exact_mod_cast h
        rw [show 1+(n:ℝ)-2*S.card=0 by linarith only [z],zero_mul,zero_mul]
      · rw [e S h]
  refine ⟨identity,?_,ker,?_,?_⟩
  · intro f g eq; simp only [Prod.mk.injEq] at eq; obtain ⟨a,b⟩ := eq
    funext x; apply mul_left_cancel₀ (show (n:ℝ)-1≠0 by exact_mod_cast (show (n:ℤ)-1≠0 by omega))
    rw [←identity,←identity,a,b]
  · rintro ⟨k,h⟩ f g eq; apply boolFourierCoeff_injective; funext S
    exact (ker f g).mp eq S (by omega)
  · intro S size; apply boolFourierCoeff_injective; funext T; rw [coeff,boolFourierCoeff_cubeChi]
    have z := boolFourierCoeff_const (n := n) 0 T; simp only [ite_self] at z
    change _=boolFourierCoeff n (fun _ => 0) T; rw [z]; split_ifs with eq
    · subst T; have h : 2*(S.card:ℝ)=n+1 := by exact_mod_cast size
      linarith only [h]
    · ring

end BooleanCube
