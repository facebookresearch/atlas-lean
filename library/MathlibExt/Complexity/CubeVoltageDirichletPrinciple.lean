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

/-- **A unit voltage drop on the cube has a unique centered minimum-energy potential.**
Between distinct vertices $x,y$, set $b_S=\chi_S(x)-\chi_S(y)$ and
$R=\sum_{S\ne\varnothing} b_S^2/|S|$. Among mean-zero scores with $f(x)-f(y)=1$, the
least total influence is $1/R$. Its unique minimizer has coefficient $b_S/(R|S|)$ at each
nonempty frequency and zero constant coefficient. The excess energy is the total influence
of the difference from this potential.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.37, p. 51, gives the spectrum of the cube Laplacian, and
Theorem 2.38 on p. 52 relates total influence to degree weights. The two-terminal variational
problem, its normalized potential and equality cases for unrestricted real scores are proved
here. -/
theorem cube_voltage_dirichlet_principle {n : ℕ} (x y : BoolCube n) (ne : x ≠ y) :
    let b := fun S => cubeChi n S x-cubeChi n S y
    let R := ∑ S : Finset (Fin n),b S^2/S.card
    let g := fun z => ∑ S : Finset (Fin n),(b S/(R*S.card))*cubeChi n S z
    let ok := fun f : BoolCube n → ℝ => (𝔼 z,f z)=0 ∧ f x-f y=1
    0<R ∧ ok g ∧ boolTotalInfluence g=1/R ∧ ∀ f,ok f →
      boolTotalInfluence f=1/R+boolTotalInfluence (fun z => f z-g z) ∧
        (boolTotalInfluence f=1/R ↔ f=g) := by
  classical
  intro b R g ok
  obtain ⟨i,hi⟩ : ∃ i,x i≠y i := by by_contra! h; exact ne (funext h)
  have inj : Function.Injective cubeVal := by
    intro a b eq; cases a <;> cases b <;> first | rfl | norm_num at eq
  have bi : b {i}≠0 := by
    dsimp only [b]; rw [cubeChi_singleton,cubeChi_singleton]
    exact sub_ne_zero.mpr (fun e => hi (inj e))
  have rp : 0<R := by
    dsimp only [R]; apply lt_of_lt_of_le (b := b {i}^2/({i} : Finset (Fin n)).card)
    · simp [bi,sq_pos_of_ne_zero]
    · exact single_le_sum (f := fun S : Finset (Fin n) => b S^2/(S.card:ℝ))
        (fun S _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (mem_univ _)
  have cf S : boolFourierCoeff n g S=b S/(R*S.card) := boolFourierCoeff_sum_mul_cubeChi ..
  have volts f : f x-f y=∑ S,boolFourierCoeff n f S*b S := by
    rw [←sum_boolFourierCoeff_mul_cubeChi f x,←sum_boolFourierCoeff_mul_cubeChi f y,
      ←sum_sub_distrib]
    exact sum_congr rfl fun S _ => by dsimp [b]; ring
  have bz : b ∅=0 := by simp [b]
  have prod S : (S.card:ℝ)*boolFourierCoeff n g S=b S/R := by
    rw [cf]; by_cases e : S.card=0
    · have z := card_eq_zero.mp e; simp [z,bz]
    · have nz : (S.card:ℝ)≠0 := by exact_mod_cast e
      rw [←div_div,div_eq_mul_inv,div_eq_mul_inv]; ring_nf; field_simp [nz]
  have vg : g x-g y=1 := by
    rw [volts]; simp_rw [cf]; have e S : b S/(R*S.card)*b S=(b S^2/S.card)/R := by ring
    simp_rw [e,←sum_div]; exact div_self rp.ne'
  have cross f :
      (∑ S : Finset (Fin n),(S.card:ℝ)*boolFourierCoeff n g S*boolFourierCoeff n f S)=
        (f x-f y)/R := by
    simp_rw [prod]; rw [volts,sum_div]; exact sum_congr rfl (fun S _ => by ring)
  have energy : boolTotalInfluence g=1/R := by
    rw [boolTotalInfluence_eq_sum_card_mul_sq]; simp_rw [sq,←mul_assoc,cross,vg]
  have mean : (𝔼 z,g z)=0 := by rw [expect_eq_boolFourierCoeff_empty,cf,bz]; simp
  refine ⟨rp,⟨mean,vg⟩,energy,?_⟩; rintro f ⟨mf,vf⟩
  have gap : boolTotalInfluence (fun z => f z-g z)=boolTotalInfluence f-1/R := by
    simp_rw [boolTotalInfluence_eq_sum_card_mul_sq,boolFourierCoeff_sub]
    have e S : (S.card:ℝ)*(boolFourierCoeff n f S-boolFourierCoeff n g S)^2=
        S.card*boolFourierCoeff n f S^2+S.card*boolFourierCoeff n g S^2-
          2*(S.card*boolFourierCoeff n g S*boolFourierCoeff n f S) := by ring
    simp_rw [e,sum_sub_distrib,sum_add_distrib,←mul_sum,cross,vf,
      ←boolTotalInfluence_eq_sum_card_mul_sq,energy]; ring
  refine ⟨by linarith only [gap],⟨?_,fun h => h ▸ energy⟩⟩; intro eq
  have z : boolTotalInfluence (fun z => f z-g z)=0 := by linarith only [eq,gap]
  rw [boolTotalInfluence_eq_sum_card_mul_sq,sum_eq_zero_iff_of_nonneg
    fun S _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)] at z
  apply boolFourierCoeff_injective; funext S; rcases S.eq_empty_or_nonempty with e|e
  · subst S; simp only [←expect_eq_boolFourierCoeff_empty,mf,mean]
  · have v := z S (mem_univ _); rw [boolFourierCoeff_sub] at v
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp v).resolve_left
      (by exact_mod_cast (card_pos.mpr e).ne')))

end BooleanCube
