/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Cyclically unregistered polynomial gap words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes polynomial messages by evaluations. The local
rotation and scale readout and global cyclic alignment certificate are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CyclicProjectiveGapWords
open Polynomial Finset

/-- **Three possible projective alignment tests for an unregistered cyclic gap pair.**
The third gap of each triple is minus the sum of its first two. An observer only
checks collinearity, and can choose the starting position independently at every key.
The three determinants refer to the successive cyclic choices of the second triple.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan evaluates polynomial messages at labelled keys. The
three-channel cyclic determinant observation is defined here. -/
def dets {R : Type*} [CommRing R] (a b p q : R) :=
  (a*q-b*p,a*(-p-q)-b*q,a*p-b*(-p-q))

/-- **Local changes of starting channel cannot hide the global cyclic alignment.**
Use real gap polynomials of degree at most $d$ and more than $6d$ distinct keys.
A local match means that at least one determinant vanishes, including zero readings.
At one named anchor both gap pairs must be nonzero. A local match everywhere is
equivalent to a global zero determinant, and no two of the three polynomial
determinants can vanish at once under the anchor assumption.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses evaluations to describe polynomial codewords. The
local-to-global cyclic alignment and the uniqueness of its branch for real gap words are proved
here. -/
theorem align (a b p q : ℝ[X]) (d : ℕ) (S : Finset ℝ) (z : ℝ)
    (bounds : a.natDegree ≤ d ∧ b.natDegree ≤ d ∧ p.natDegree ≤ d ∧ q.natDegree ≤ d)
    (many : 6 * d < S.card) (anchor : a.eval z ≠ 0 ∨ b.eval z ≠ 0)
    (other : p.eval z ≠ 0 ∨ q.eval z ≠ 0) :
    let D := dets a b p q
    ((∀ x∈S,let e := dets (a.eval x) (b.eval x) (p.eval x) (q.eval x)
      e.1=0 ∨ e.2.1=0 ∨ e.2.2=0) ↔ D.1=0 ∨ D.2.1=0 ∨ D.2.2=0) ∧
      ¬((D.1=0 ∧ D.2.1=0) ∨ (D.2.1=0 ∧ D.2.2=0) ∨ (D.2.2=0 ∧ D.1=0)) := by
  intro D; obtain ⟨ha,hb,hp,hq⟩ := bounds
  have ev (x : ℝ) : (D.1.eval x,D.2.1.eval x,D.2.2.eval x)=
      dets (a.eval x) (b.eval x) (p.eval x) (q.eval x) := by simp [D,dets]
  let F := D.1*D.2.1*D.2.2
  have deg : F.natDegree≤6*d := by dsimp [F,D,dets]; compute_degree; omega
  constructor
  · constructor
    · intro h; have eq : F=0 := by
        apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : S ↦ (i:ℝ)) Subtype.val_injective
        · intro i; have k := h i i.2; rw [←ev] at k
          simp only [F,eval_mul,eval_zero,mul_eq_zero]; tauto
        · simp only [natDegree_zero,_root_.max_zero,Fintype.card_coe]; omega
      change D.1*D.2.1*D.2.2=0 at eq; simpa only [mul_eq_zero,or_assoc] using eq
    · intro h x _; rw [←ev]; rcases h with h|h|h <;> simp [h]
  · have no (u v s t : ℝ) (live : u≠0 ∨ v≠0) (out : s≠0 ∨ t≠0)
        (h : u*t-v*s=0) (k : u*(-s-t)-v*t=0) : False := by
      have pos : 0<s^2+s*t+t^2 := by
        rcases out with e|e <;> nlinarith only [sq_pos_of_ne_zero e,sq_nonneg (s+2*t)]
      have u0 : u=0 := by apply mul_right_cancel₀ pos.ne'; linear_combination t*h-s*k
      have v0 : v=0 := by apply mul_right_cancel₀ pos.ne'; linear_combination -(s+t)*h-t*k
      tauto
    have sum : D.1+D.2.1+D.2.2=0 := by dsimp [D,dets]; ring
    intro bad; have both : D.1=0 ∧ D.2.1=0 := by
      rcases bad with h|⟨f,g⟩|⟨g,e⟩
      · exact h
      · rw [f,g,add_zero,add_zero] at sum; exact ⟨sum,f⟩
      · rw [e,g,zero_add,add_zero] at sum; exact ⟨e,sum⟩
    have f := congrArg (eval z) both.1; have g := congrArg (eval z) both.2
    simp only [D,dets,eval_sub,eval_neg,eval_zero,eval_mul] at f g
    exact no _ _ _ _ anchor other f g

end MathlibExt.InformationTheory.CyclicProjectiveGapWords
