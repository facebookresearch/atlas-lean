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
# Private padding of mixed-priority witness sets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first witnesses for covered assignments, pp. 29–30. Vadhan assigns an input to its first
satisfying clause. The mixed-priority coincidence grid and its finite calibration theorem are
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PrivatePaddingWitnessCoincidences

/-- **Owner coincidence after private padding of the two witness sets.** Use a uniform
random order of the padded union for shared priority and independent uniform random
orders of the two padded sets otherwise. Under shared
priority the common owner must be earliest in the entire padded union; under independent
priorities it must win in each set. Here $a,b,u$ are the two original sizes and their
union size. The positive amplitudes include intersection size, mode weight and gain.
Dummy witnesses in the two sets are distinct and cannot themselves cause a match.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first witnesses for covered assignments, pp. 29–30. Vadhan uses an earliest witness to
assign ownership. The privately padded joint experiment is defined here. -/
noncomputable def readout (a b u g h x y : ℝ) := g/(u+x+y)+h/((a+x)*(b+y))

private theorem leading (a b c d g h G H : ℝ) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (pd : 0 < d)
    (fit : ∀ i : Fin 4,g/(a+i.val)+h/(b+i.val)=G/(c+i.val)+H/(d+i.val)) : g+h=G+H := by
  have e (n : ℕ) (hn : n<4) :
      (g*(b+n)+h*(a+n))*((c+n)*(d+n))=(G*(d+n)+H*(c+n))*((a+n)*(b+n)) := by
    have q := fit ⟨n,hn⟩; change g/(a+n)+h/(b+n)=G/(c+n)+H/(d+n) at q
    field_simp [show a+n≠0 by positivity,show b+n≠0 by positivity,
      show c+n≠0 by positivity,show d+n≠0 by positivity] at q; linear_combination q
  linear_combination (e 3 (by decide)-3*e 2 (by decide)+3*e 1 (by decide)-e 0 (by decide))/6

private theorem axis (a A g G h H : ℝ) (pa : 0 < a) (pA : 0 < A) (nz : h ≠ 0)
    (fit : ∀ i : Fin 4,g+h/(a+i.val)=G+H/(A+i.val)) : g=G ∧ h=H ∧ a=A := by
  have e (n : ℕ) (hn : n<4) : (g-G)*((a+n)*(A+n))+h*(A+n)-H*(a+n)=0 := by
    have q := fit ⟨n,hn⟩; change g+h/(a+n)=G+H/(A+n) at q
    field_simp [show a+n≠0 by positivity,show A+n≠0 by positivity] at q; linear_combination q
  have eq : g=G := by linear_combination (e 2 (by decide)-2*e 1 (by decide)+e 0 (by decide))/2
  subst G; have hh : h=H := by linear_combination e 1 (by decide)-e 0 (by decide)
  subst H; refine ⟨rfl,rfl,?_⟩; apply mul_left_cancel₀ nz; linear_combination -(e 0 (by decide))

/-- **Sixteen padding readings identify both sizes, their union and the two mode amplitudes.**
Use every pair of padding counts from zero through three. Original set and union sizes
are positive, and neither reference mode has zero amplitude. With positive comparison
sizes, agreement on this grid forces all five parameters to agree. Equal-sized sets and
containment are allowed, as long as the two contributions remain present.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first witnesses for covered assignments, pp. 29–30. Vadhan samples among witnessing
clauses. The finite two-axis calibration for privately padded ownership coincidences is proved
here. -/
theorem identify (a b u g h A B U G H : ℝ) (pa : 0 < a) (pb : 0 < b) (pu : 0 < u)
    (pA : 0 < A) (pB : 0 < B) (pU : 0 < U) (pg : g ≠ 0) (ph : h ≠ 0) :
    (∀ i j : Fin 4,readout a b u g h i.val j.val=readout A B U G H i.val j.val) ↔
      a=A ∧ b=B ∧ u=U ∧ g=G ∧ h=H := by
  constructor
  · intro fit
    have x i : g+h/(a+(i : Fin 4).val)=G+H/(A+i.val) := by
      apply leading (u+i.val) b (U+i.val) B g (h/(a+i.val)) G (H/(A+i.val))
        (by positivity) pb (by positivity) pB
      intro j; simpa [readout,div_div] using fit i j
    have y j : g+h/(b+(j : Fin 4).val)=G+H/(B+j.val) := by
      apply leading (u+j.val) a (U+j.val) A g (h/(b+j.val)) G (H/(B+j.val))
        (by positivity) pa (by positivity) pA
      intro i; simpa [readout,div_div,mul_comm,add_right_comm] using fit i j
    obtain ⟨ge,he,ae⟩ := axis a A g G h H pa pA ph x
    obtain ⟨_,_,be⟩ := axis b B g G h H pb pB ph y
    subst A; subst B; subst H; subst G
    have z : g/u+h/(a*b)=g/U+h/(a*b) := by simpa [readout] using fit 0 0
    have k : g/u=g/U := add_right_cancel z
    rw [div_eq_div_iff pu.ne' pU.ne'] at k
    exact ⟨rfl,rfl,(mul_left_cancel₀ pg k).symm,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩ _ _; rfl

end MathlibExt.Probability.PrivatePaddingWitnessCoincidences
