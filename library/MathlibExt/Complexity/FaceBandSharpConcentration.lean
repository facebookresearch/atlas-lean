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

/-- **Sharp spectral concentration for scores carried by a prescribed coordinate face.**
Freeze the last $m$ coordinates at a fixed pattern. For each frequency $S$ of the free
coordinates prescribe a set $B_S$ of fixed-coordinate frequencies to observe. The
largest possible fraction of squared Fourier mass in this band is $2^{-m}\max_S|B_S|$.
For nonzero $g$ on the face the fraction is maximal (equivalently, for arbitrary $g$ the band
energy equals $2^{-m}\max_S|B_S|$ times the total energy) exactly when $B_S$ has maximal
cardinality for every $S$ in the nonzero Fourier support of $g$; frequencies where the coefficient
of $g$ is zero are not constrained. A single free character on the face attains the maximum.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 3.12, p. 73, describes the Fourier coefficients of an
affine-flat indicator. The sharp band fraction and all extremizers for scores on a coordinate
face are proved here. -/
theorem face_band_sharp_concentration {n m : ℕ} (y₀ : BoolCube m)
    (B : Finset (Fin n) → Finset (Finset (Fin m))) :
    let coeff := fun (g : BoolCube n → ℝ) (S : Finset (Fin n)) (T : Finset (Fin m)) =>
      boolFourierCoeff m (fun y => boolFourierCoeff n (fun x => if y=y₀ then g x else 0) S) T
    let E := fun g : BoolCube n → ℝ => (𝔼 x,g x^2)/(2:ℝ)^m
    let band := fun g => ∑ S,∑ T∈B S,(coeff g S T)^2
    ∃ S₀ : Finset (Fin n), (∀ S,(B S).card≤(B S₀).card) ∧
      (∀ g,band g ≤ (B S₀).card/(2:ℝ)^m * E g ∧
        (band g=(B S₀).card/(2:ℝ)^m * E g ↔
          ∀ S,boolFourierCoeff n g S≠0 → (B S).card=(B S₀).card)) ∧
      0<E (cubeChi n S₀) ∧ band (cubeChi n S₀)=(B S₀).card/(2:ℝ)^m * E (cubeChi n S₀) := by
  classical
  intro coeff E band
  obtain ⟨S₀,_,maximal⟩ := exists_max_image univ (fun S => (B S).card) univ_nonempty
  have mx S := maximal S (mem_univ _)
  let N := (2:ℝ)^m; have pn : 0<N := pow_pos (by norm_num) _
  have val g S T : coeff g S T=boolFourierCoeff n g S*cubeChi m T y₀/N := by
    have e y : boolFourierCoeff n (fun x => if y=y₀ then g x else 0) S=
        if y=y₀ then boolFourierCoeff n g S else 0 := by split_ifs <;> simp_all
    dsimp only [coeff]; rw [boolFourierCoeff_eq_sum_div_two_pow]
    simp_rw [e,ite_mul,zero_mul]; simp [N]
  have sq g S T : (coeff g S T)^2=(boolFourierCoeff n g S)^2/N^2 := by
    rw [val,div_pow,mul_pow,show (cubeChi m T y₀)^2=1 by rw [sq,cubeChi_mul_self],mul_one]
  have total g : N^2*band g=∑ S,((B S).card:ℝ)*(boolFourierCoeff n g S)^2 := by
    dsimp only [band]; simp_rw [sq,sum_const,nsmul_eq_mul]; rw [mul_sum]; apply sum_congr rfl
    intro S _; field_simp [pn.ne']
  have price g : N^2*((B S₀).card/(2:ℝ)^m*E g)=∑ S,((B S₀).card:ℝ)*(boolFourierCoeff n g S)^2 := by
    rw [←mul_sum,←expect_sq_eq_sum_boolFourierCoeff_sq]; dsimp only [E,N]; field_simp
  have gap g : N^2*((B S₀).card/(2:ℝ)^m*E g-band g)=
      ∑ S,(((B S₀).card:ℝ)-(B S).card)*(boolFourierCoeff n g S)^2 := by
    rw [mul_sub,price,total,←sum_sub_distrib]; apply sum_congr rfl; intro S _; ring
  have cs g : band g≤(B S₀).card/(2:ℝ)^m*E g ∧
      (band g=(B S₀).card/(2:ℝ)^m*E g ↔ ∀ S,boolFourierCoeff n g S≠0 → (B S).card=(B S₀).card) := by
    have order S : ((B S).card:ℝ)≤(B S₀).card := by exact_mod_cast mx S
    have nn S := mul_nonneg (sub_nonneg.mpr (order S)) (sq_nonneg (boolFourierCoeff n g S))
    have mult := sq_pos_of_pos pn
    refine ⟨?_,?_⟩
    · apply sub_nonneg.mp; apply nonneg_of_mul_nonneg_right _ mult; rw [gap]
      exact sum_nonneg fun i _ => nn i
    constructor
    · intro eq S ne; have z := gap g; rw [eq,sub_self,mul_zero] at z
      have e := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp z.symm S (mem_univ S)
      exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (pow_ne_zero _ ne))).symm
    · intro all; have z := gap g
      have q : (∑ S,(((B S₀).card:ℝ)-(B S).card)*(boolFourierCoeff n g S)^2)=0 := by
        apply sum_eq_zero; intro S _; by_cases ne : boolFourierCoeff n g S=0
        · simp [ne]
        · rw [all _ ne,sub_self,zero_mul]
      rw [q] at z; exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left mult.ne')).symm
  refine ⟨S₀,mx,cs,?_,(cs _).2.mpr ?_⟩
  · dsimp only [E]
    simp_rw [show ∀ x,(cubeChi n S₀ x)^2=1 from fun x => by rw [pow_two,cubeChi_mul_self]]
    simp
  · intro S ne; by_contra bad; have ns : S₀≠S := fun e => bad (e ▸ rfl)
    simp [boolFourierCoeff_cubeChi,ns] at ne

end BooleanCube
