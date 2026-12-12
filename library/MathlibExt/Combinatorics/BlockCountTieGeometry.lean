/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Overlap geometry from ties in sampled block counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2, set designs, pp. 73–74. Vadhan formulates designs through small block
intersections. The tie measurements and their global size ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BlockCountTieGeometry

/-- **Single and ordered double probes tying the hit counts of two blocks.** The
ambient population has size $N$, the block sizes are $u,v$, and the shared size is $s$.
For $N>0$ take independent uniform probes with replacement. One probe ties if it is
neutral. Two probes also tie when one is exclusive to each block, in either order.
These are unnormalized counts; probabilities divide by the common population size
or its square.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2, set designs, pp. 73–74. Vadhan describes set designs by their intersections.
The pair of tie-count readings is defined here. -/
def ties (N u v s : ℝ) := let z := N-u-v+2*s; (z,z^2+2*(u-s)*(v-s))

/-- **Tie counts recover every symmetric difference and the block sizes up to one isometry.**
For two block families on ground sets of equal known size, observe one- and two-probe tie
counts for every pair. They agree precisely when all symmetric difference sizes agree and
all block sizes are either translated by one constant or reflected about one common point.
Only one global choice of sign is needed, even if some sizes coincide. It suffices to
have a named anchor; neither injectivity nor distinct anchor sizes is required. The
criterion works algebraically for real size and overlap tables without realizability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2, set designs, pp. 73–74. Vadhan asks for packings with small intersections. The
global size ambiguity for equality-only samples of block counts is proved here. -/
theorem fibers {I : Type*} (o : I) (N : ℝ) (a b : I → ℝ) (s t : I → I → ℝ) :
    (∀ i j,ties N (a i) (a j) (s i j)=ties N (b i) (b j) (t i j)) ↔
      (∀ i j,a i+a j-2*s i j=b i+b j-2*t i j) ∧
        ((∃ c : ℝ,∀ i,b i=a i+c) ∨ ∃ c : ℝ,∀ i,b i=c-a i) := by
  have localLaw (u v S U V T : ℝ) : ties N u v S=ties N U V T ↔
      u+v-2*S=U+V-2*T ∧ (u-v)^2=(U-V)^2 := by
    simp only [ties,Prod.mk.injEq]; constructor
    · rintro ⟨h,k⟩; refine ⟨by linarith only [h],?_⟩
      linear_combination -2*k+(u+v-2*S+U+V-2*T-2*(N-u-v+2*S+N-U-V+2*T))* (-h)
    · rintro ⟨h,k⟩; refine ⟨by linarith only [h],?_⟩
      linear_combination ((u+v-2*S+U+V-2*T)/2-(N-u-v+2*S+N-U-V+2*T))*h-k/2
  constructor
  · intro obs; have eq i j := localLaw _ _ _ _ _ _ |>.mp (obs i j)
    let x := fun i ↦ a i-a o; let y := fun i ↦ b i-b o
    have squares i : (x i)^2=(y i)^2 := (eq i o).2
    have pairs i j : x i*x j=y i*y j := by
      dsimp only [x,y] at *; linear_combination (squares i+squares j-(eq i j).2)/2
    refine ⟨fun i j ↦ (eq i j).1,?_⟩; by_cases h : ∀ i,x i=y i
    · left; refine ⟨b o-a o,fun i ↦ ?_⟩; have v := h i; dsimp only [x,y] at v; linarith
    · push Not at h; obtain ⟨k,hk⟩ := h
      have factor : (x k-y k)*(x k+y k)=0 := by linear_combination squares k
      have neg := (mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr hk)
      have nz : y k≠0 := by intro q; rw [q,add_zero] at neg; exact hk (neg.trans q.symm)
      right; refine ⟨b o+a o,fun i ↦ ?_⟩; have v := pairs k i
      rw [eq_neg_of_add_eq_zero_left neg] at v
      have z : y i= -x i := by apply mul_left_cancel₀ nz; linear_combination -v
      dsimp only [x,y] at z; linarith
  · rintro ⟨eq,⟨c,h⟩|⟨c,h⟩⟩ i j <;> apply (localLaw ..).mpr <;>
      refine ⟨eq i j,?_⟩ <;> rw [h i,h j] <;> ring

end MathlibExt.Combinatorics.BlockCountTieGeometry
