/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.AverageSubcodeSupport
public import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.NormNum

/-!
# A ternary plane with an inactive coordinate

The code consists of $(a,b,0)$ with $a,b$ in the three-element field. Its four lines have
support sizes $1,1,2,2$. The whole plane is the unique two-dimensional subcode. Counting the
third coordinate toward the effective length would give the wrong mean in both cases.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace AverageSubcodeSupportTest

open Cslib.CodingTheory Cslib.CodingTheory.AverageSubcodeSupport Module Finset

/-- **Ternary plane with a zero column.**
The length-three code over the field of three elements consists of all words with last entry zero.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.16(1), p. 156, poses the mean-support problem.
This diagnostic plane is chosen here. -/
def plane : LinearCode (ZMod 3) (Fin 3) := (LinearMap.proj (2 : Fin 3)).ker

private lemma rank_plane : finrank (ZMod 3) plane = 2 := by
  let f : Dual (ZMod 3) (Fin 3 → ZMod 3) := LinearMap.proj 2
  have hf : f ≠ 0 := by
    intro h
    have e := LinearMap.congr_fun h (fun _ ↦ 1)
    exact one_ne_zero (α := ZMod 3) e
  have hh := Dual.finrank_ker_add_one_of_ne_zero hf
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at hh
  change finrank (ZMod 3) f.ker = 2
  omega

private lemma eff_plane : supportSize plane ⊤ = 2 := by
  classical
  rw [supportSize_eq]
  suffices he : _ = univ.erase (2 : Fin 3) by
    exact (congrArg card he).trans (by decide)
  ext i
  simp only [mem_filter, mem_univ, true_and, Submodule.mem_top, mem_erase, and_true]
  constructor
  · rintro ⟨w, hw⟩ rfl
    exact hw w.prop
  · intro hi
    let w : Fin 3 → ZMod 3 := Pi.single i 1
    have hm : w ∈ plane := by
      change w 2 = 0
      simp [w, hi.symm]
    exact ⟨⟨w, hm⟩, by simp [w]⟩

example : ((∑ D ∈ family plane 1, supportSize plane D : ℕ) : ℝ) / (family plane 1).card =
    3 / 2 := by
  rw [mean_support plane (by decide : 0 < 1) (by rw [rank_plane]; decide), rank_plane, eff_plane]
  norm_num

example : ((∑ D ∈ family plane 2, supportSize plane D : ℕ) : ℝ) / (family plane 2).card = 2 := by
  rw [mean_support plane (by decide : 0 < 2) (by rw [rank_plane]), rank_plane, eff_plane]
  norm_num

end AverageSubcodeSupportTest
