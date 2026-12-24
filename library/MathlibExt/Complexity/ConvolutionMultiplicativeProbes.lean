/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **A nonzero real linear measurement multiplicative for convolution reads one Walsh frequency.**
On the uniform finite cube, each coefficient turns convolution into ordinary multiplication.
Conversely, a linear measurement with this property is either zero or reads a unique
coefficient on every input. In the latter case the selected parity measures one, and every
other parity measures zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 1.27, p. 30, gives the Fourier coefficient of a convolution as a
product. The converse classification of all nonzero real linear measurements that turn
convolution into multiplication, including uniqueness of the frequency, is proved here. -/
theorem convolution_multiplicative_probes {n : ℕ} (L : (BoolCube n → ℝ) →ₗ[ℝ] ℝ) :
    (∀ f g,L (boolConv f g)=L f*L g) ↔ L=0 ∨
      ∃! S : Finset (Fin n),∀ f,L f=boolFourierCoeff n f S := by
  classical
  have expand f : L f=∑ S,boolFourierCoeff n f S*L (cubeChi n S) := by
    have e : f=∑ S,boolFourierCoeff n f S • cubeChi n S := by
      funext x; rw [Finset.sum_apply]; exact (sum_boolFourierCoeff_mul_cubeChi f x).symm
    conv_lhs => rw [e,map_sum];
    simp only [map_smul,smul_eq_mul]
  have test S T : boolConv (cubeChi n S) (cubeChi n T)=if S=T then cubeChi n S else fun _ => 0 := by
    apply boolFourierCoeff_injective; funext U; rw [boolFourierCoeff_boolConv]; split_ifs with eq
    · subst T; simp [boolFourierCoeff_cubeChi]
    · by_cases s : S=U <;> by_cases t : T=U <;> simp_all [boolFourierCoeff_cubeChi]
  constructor
  · intro mult; by_cases zero : L=0
    · exact Or.inl zero
    · right; obtain ⟨S,hit⟩ : ∃ S,L (cubeChi n S)≠0 := by
        by_contra! van; apply zero; apply LinearMap.ext; intro f; rw [expand]; simp [van]
      have sq := mult (cubeChi n S) (cubeChi n S); rw [test,ite_eq_left rfl] at sq
      have one : L (cubeChi n S)=1 := by
        have z : L (cubeChi n S)*(L (cubeChi n S)-1)=0 := by linarith only [sq]
        exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hit)
      have other T (ne : S≠T) : L (cubeChi n T)=0 := by
        have e := mult (cubeChi n S) (cubeChi n T); rw [test,ite_eq_right ne,one,one_mul] at e
        change L 0=_ at e; simpa only [map_zero] using e.symm
      have read f : L f=boolFourierCoeff n f S := by
        rw [expand,sum_eq_single S,one,mul_one]
        · intro T _ ne; rw [other T ne.symm,mul_zero]
        · simp
      refine ⟨S,read,?_⟩; intro T h; by_contra ne; have e := h (cubeChi n S)
      simp [one,boolFourierCoeff_cubeChi,Ne.symm ne] at e
  · rintro (rfl|⟨S,read,_⟩)
    · simp
    · intro f g; simp only [read,boolFourierCoeff_boolConv]

end BooleanCube
