/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Unlabelled returns recover the hidden refresh rate and the cycle-length mass profile.**
Start in the permutation-invariant law. At each step, independently of the past, the
permutation step is kept with probability $r$ in $(0,1)$; otherwise a fresh state is
drawn independently from that law. Write $c<1$ for the chance that independent
stationary draws coincide. With maximum cycle length $N$, observations at lags one
through $N$ and at one and two common multiples of all possible lengths determine
$r$, $c$ and the total stationary mass on cycles of each length. The histogram need
not determine the number of states or individual stationary masses.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, uses finite full-support probability spaces. The
noisy permutation experiment and its finite return-data inverse are proved here. -/
theorem refreshed_permutation_return_inverse (N L : ℕ) (pL : 0 < L)
    (align : ∀ i : Fin N, i.val + 1 ∣ L) (a b : Fin N → ℝ) (r s c d : ℝ)
    (mass : (∀ i,0≤a i ∧ 0≤b i) ∧ (∑ i,a i)=1 ∧ (∑ i,b i)=1)
    (rates : r∈Ioo (0:ℝ) 1 ∧ s∈Ioo (0:ℝ) 1) (floor : c<1 ∧ d<1) :
    let H := fun (w : Fin N → ℝ) (k : ℕ) => ∑ i,if i.val+1 ∣ k then w i else 0
    let P := fun (u e : ℝ) w k => e+(H w k-e)*u^k
    (P r c a L=P s d b L ∧ P r c a (2*L)=P s d b (2*L) ∧
      (∀ i : Fin N,P r c a (i.val+1)=P s d b (i.val+1))) ↔ r=s ∧ c=d ∧ a=b := by
  intro H P; have pr := rates.1.1; have ps := rates.2.1
  have read w k (m : ∑ i,w i=1) (al : ∀ i : Fin N,i.val+1 ∣ k) : H w k=1 := by simp [H,al,m]
  have dbl (i : Fin N) : i.val+1 ∣ 2*L := dvd_mul_of_dvd_right (align i) _
  have rt : 0<1-r^L := sub_pos.mpr (pow_lt_one₀ pr.le rates.1.2 pL.ne')
  have st : 0<1-s^L := sub_pos.mpr (pow_lt_one₀ ps.le rates.2.2 pL.ne')
  constructor
  · rintro ⟨x,y,z⟩; dsimp only [P] at x y
    rw [read _ _ mass.2.1 align,read _ _ mass.2.2 align] at x
    rw [read _ _ mass.2.1 dbl,read _ _ mass.2.2 dbl,mul_comm 2 L,pow_mul,pow_mul] at y
    let U := c+(1-c)*r^L; let V := c+(1-c)*(r^L)^2
    have small : 0<1-U := by dsimp only [U]; nlinarith only [mul_pos (sub_pos.mpr floor.1) rt]
    have diff : U-V=(1-U)*r^L := by dsimp only [U,V]; ring
    have other : U-V=(1-U)*s^L := by dsimp only [U,V]; rw [x,y]; ring
    have eq := (pow_left_inj₀ pr.le ps.le pL.ne').mp (mul_left_cancel₀ small.ne'
        (diff.symm.trans other))
    subst s; have ce : c=d := by apply mul_right_cancel₀ rt.ne'; linear_combination x
    subst d; have profile (i : Fin N) : H a (i.val+1)=H b (i.val+1) := by
      apply mul_right_cancel₀ (pow_pos pr (i.val+1)).ne'
      have b0 := z i; dsimp only [P] at b0; linear_combination b0
    refine ⟨rfl,rfl,funext fun i => ?_⟩
    suffices key : ∀ n : ℕ,∀ i : Fin N,i.val=n → a i=b i by exact key _ i rfl
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro j eq; have f := profile j
      let R := (univ : Finset (Fin N)).erase j
      have same : ∀ i∈R,
          (if i.val+1∣j.val+1 then a i else 0)=(if i.val+1∣j.val+1 then b i else 0) := by
        intro i hi; split_ifs with h
        · have ne : i≠j := (mem_erase.mp hi).1
          have le := Nat.le_of_dvd (Nat.succ_pos _) h
          have small : i.val<n := by have v : i.val≠j.val := fun e => ne (Fin.ext e); omega
          exact ih _ small i rfl
        · rfl
      have sums := sum_congr rfl same; dsimp only [H] at f
      rw [←sum_erase_add _ _ (mem_univ j),←sum_erase_add (univ : Finset (Fin N)) (fun i
          => if i.val+1∣j.val+1 then b i else 0) (mem_univ j)] at f
      simp only [dvd_refl,ite_true] at f; linarith only [f,sums]
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl,fun _ => rfl⟩

end MathlibExt.Probability
