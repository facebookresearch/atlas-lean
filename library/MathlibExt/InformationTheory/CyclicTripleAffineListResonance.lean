/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Cyclic reassignment of affine-word endpoints

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses evaluations to encode polynomial messages. Here the
three outputs at an interior site have lost their word labels.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CyclicTripleAffineListResonance

/-- **Unnormalized affine symbol at an interior location specified by its left-to-right odds.**
The left endpoint has weight $t$ and the right endpoint weight one; division
by $1+t$ is common to every symbol and does not affect list equality. With
three labels, right-end reassignment advances the right index cyclically.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan forms words by polynomial evaluation. Here the three
evaluation outputs at each common key have no message labels. -/
noncomputable def value (x y : Fin 3 → ℝ) (t : ℝ) (i j : Fin 3) := t*x i+y j

/-- **Only one interior probe can hide a cyclic reassignment between two triples.**
The three left values are pairwise distinct, as are the three right values.
At positive left-to-right location odds compare the three original pairings
with those that advance every right index once. The unordered lists agree
exactly when the right values are that odds times the cyclically advanced
left values plus one offset. Even containment of the reassigned support in
the original support suffices. No two distinct positive odds pass that test.
Conversely at every prescribed positive odds there is a distinct right triple
giving this ambiguity for the fixed left triple.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes using evaluations of individual polynomials. The
exceptional location here comes from matching lists of three affine outputs without labels. -/
theorem location (x y : Fin 3 → ℝ) (left : Function.Injective x) (right : Function.Injective y) :
    let same := fun (y : Fin 3 → ℝ) (t : ℝ) ↦ ∀ i,∃ j,value x y t i (i+1)=value x y t j j
    (∀ t : ℝ,0<t → (same y t ↔ ∃ c : ℝ,∀ i,y i=t*x (i+1)+c)) ∧
      (∀ t T : ℝ,0<t → 0<T → same y t → same y T → t=T) ∧
      ∀ t : ℝ,0<t → ∃ Y : Fin 3 → ℝ,Function.Injective Y ∧ same Y t := by
  intro same
  have suff (v : Fin 3 → ℝ) (t c : ℝ) (all : ∀ i,v i=t*x (i+1)+c) : same v t := by
    intro i; refine ⟨i+2,?_⟩; simp only [value,all]; have e : i+2+1=i := by omega
    have f : i+1+1=i+2 := by omega
    rw [e,f]; ring
  have necessary (t : ℝ) (pt : 0<t) (obs : same y t) (i : Fin 3) :
      t*x i+y (i+1)=t*x (i+2)+y (i+2) := by
    obtain ⟨j,h⟩ := obs i; dsimp [value] at h
    have first : j≠i := by rintro rfl; have e := right (add_left_cancel h); omega
    have next : j≠i+1 := by
      rintro rfl
      have e := left (mul_left_cancel₀ pt.ne' (add_right_cancel h))
      omega
    have last : j=i+2 := by omega
    rwa [last] at h
  have iff (t : ℝ) (pt : 0<t) : same y t ↔ ∃ c : ℝ,∀ i,y i=t*x (i+1)+c := by
    refine ⟨fun obs ↦ ⟨y 0-t*x 1,?_⟩,fun ⟨c,h⟩ ↦ suff y t c h⟩
    have ha := necessary t pt obs 1; have hb := necessary t pt obs 2
    change t*x 1+y 2=t*x 0+y 0 at ha; change t*x 2+y 0=t*x 1+y 1 at hb
    intro i; fin_cases i
    · change y 0=t*x 1+(y 0-t*x 1); ring
    · change y 1=t*x 2+(y 0-t*x 1); linear_combination -hb
    · change y 2=t*x 0+(y 0-t*x 1); linear_combination ha
  refine ⟨iff,?_,?_⟩
  · intro t T pt pT ht hT; obtain ⟨c,h⟩ := (iff t pt).mp ht; obtain ⟨C,H⟩ := (iff T pT).mp hT
    apply mul_right_cancel₀ (sub_ne_zero.mpr (left.ne (by decide : (1:Fin 3)≠2)))
    have u := h 0; have U := H 0; have v := h 1; have V := H 1
    change y 0=t*x 1+c at u; change y 0=T*x 1+C at U
    change y 1=t*x 2+c at v; change y 1=T*x 2+C at V
    linear_combination U-u-V+v
  · intro t pt; refine ⟨fun i ↦ t*x (i+1),?_,suff _ t 0 (fun _ ↦ (add_zero _).symm)⟩
    intro i j e; exact add_right_cancel (left (mul_left_cancel₀ pt.ne' e))

end MathlibExt.InformationTheory.CyclicTripleAffineListResonance
