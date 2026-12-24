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

/-- **Nearest flat real spectra come from rounding the signs of the Walsh coefficients.**
At a prescribed magnitude $t>0$, the least uniform mean squared distance from $f$ to a real
table whose coefficients all have magnitude $t$ is $\mathbb E f^2+2^n t^2-2t\sum_S|\widehat f(S)|$.
All minimizing tables align their coefficients with those of $f$ wherever these are nonzero.
Zero coefficients allow either sign. No sign restriction is imposed on the reconstructed table.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.14, p. 86, asks for the spectral one-norm bound for a table
of energy at most one and for sign-valued attainment in even dimensions. The complete
least-square projection onto real flat spectra, including ties and the exact relation to the
one-norm deficit, is proved here; the rounded real table need not be sign-valued. -/
theorem nearest_flat_walsh_rounding {n : ℕ} (f : BoolCube n → ℝ) (t : ℝ) (ht : 0 < t) :
    let c := boolFourierCoeff n f
    let flat := fun g : BoolCube n → ℝ => ∀ S, |boolFourierCoeff n g S|=t
    let err := fun g : BoolCube n → ℝ => 𝔼 x,(f x-g x)^2
    let M := (𝔼 x,f x^2)+(2:ℝ)^n*t^2-2*t*(∑ S, |c S|)
    IsLeast {z | ∃ g,flat g ∧ err g=z} M ∧ ∀ g,flat g →
      (err g=M ↔ ∀ S, (0<c S → boolFourierCoeff n g S=t) ∧
        (c S<0 → boolFourierCoeff n g S= -t)) := by
  classical
  intro c flat err M
  have sqg g (hg : flat g) S : boolFourierCoeff n g S^2=t^2 := by rw [←sq_abs,hg]
  have lower g (hg : flat g) S : 0 ≤ t*|c S|-c S*boolFourierCoeff n g S := by
    have b := le_abs_self (c S*boolFourierCoeff n g S); rw [abs_mul,hg] at b; linarith only [b]
  have diff g (hg : flat g) : err g-M=2*(∑ S,(t*|c S|-c S*boolFourierCoeff n g S)) := by
    dsimp only [err,M]
    simp_rw [expect_sq_eq_sum_boolFourierCoeff_sq,boolFourierCoeff_sub,sub_sq,sqg g hg]
    simp_rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
      Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,←mul_sum]
    dsimp only [c]; ring_nf; rw [←sum_mul]; ring
  have char g (hg : flat g) : err g=M ↔ ∀ S,(0<c S → boolFourierCoeff n g S=t) ∧
      (c S<0 → boolFourierCoeff n g S= -t) := by
    have eq : err g=M ↔ (∑ S,(t*|c S|-c S*boolFourierCoeff n g S))=0 := by
      have h := diff g hg; constructor <;> intro v <;> linarith only [h,v]
    rw [eq,sum_eq_zero_iff_of_nonneg fun S _ => lower g hg S]; constructor
    · intro van S; have h := van S (mem_univ _); constructor
      · intro pos; rw [abs_of_pos pos] at h
        have z : c S*(boolFourierCoeff n g S-t)=0 := by linarith only [h]
        exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left pos.ne')
      · intro neg; rw [abs_of_neg neg] at h
        have z : c S*(boolFourierCoeff n g S+t)=0 := by linarith only [h]
        have e := (mul_eq_zero.mp z).resolve_left neg.ne
        linarith only [e]
    · intro align S _; rcases lt_trichotomy (c S) 0 with h|h|h
      · rw [(align S).2 h,abs_of_neg h]; ring
      · simp [h]
      · rw [(align S).1 h,abs_of_pos h]; ring
  let d := fun S => if c S<0 then -t else t
  let g := fun x => ∑ S,d S*cubeChi n S x
  have cf S : boolFourierCoeff n g S=d S := boolFourierCoeff_sum_mul_cubeChi ..
  have fl : flat g := by intro S; rw [cf]; dsimp [d]; split_ifs <;> simp [ht.le]
  refine ⟨⟨⟨g,fl,(char g fl).mpr ?_⟩,?_⟩,char⟩
  · intro S; rw [cf]; exact ⟨fun h => ite_eq_right (not_lt.mpr h.le),fun h => ite_eq_left h⟩
  · rintro z ⟨h,hh,rfl⟩; have pos := sum_nonneg (s := univ) fun S _ => lower h hh S
    linarith only [diff h hh,pos]

end BooleanCube
