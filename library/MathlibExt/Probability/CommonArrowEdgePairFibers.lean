/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Paired edge observations under a shared time direction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, directed and undirected edges, p. 35. Vadhan contrasts directed transitions with symmetric
edge multiplicities. The two-draw observation law and its ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.CommonArrowEdgePairFibers
open Finset

/-- **Two edge reports using one common orientation.** The involution $r$ exchanges
an edge with its reverse, $f$ is the edge mass, and $p$ is the chance of reversing both
reports. Given either orientation, the two underlying edges are independent with the
same law $f$ before reversal.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, directed and undirected edges, p. 35. Vadhan distinguishes directed from undirected
edges. This paired observation experiment is defined here. -/
def twin {I : Type*} (r : I → I) (f : I → ℝ) (p : ℝ) (i j : I) :=
  (1-p)*f i*f j + p*f (r i)*f (r j)

/-- **Shared-orientation pairs identify the law up to a global reversal.** On a finite
edge set with a reversing involution, take two normalized real mass tables, the first
not invariant under reversal. Their paired observations agree precisely when the tables
and rates agree, or one table is the reversed other and the rates are complementary.
This includes a fair reversal coin. The identity extends to signed normalized tables
and to real mixture weights outside the probability interval.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, directed and undirected edges, p. 35. Vadhan distinguishes edge directions. The complete
ambiguity under a hidden common direction is proved here. -/
theorem fibers {I : Type*} [Fintype I] (r : Equiv.Perm I) (ir : Function.Involutive r)
    (f g : I → ℝ) (p q : ℝ) (nf : (∑ i, f i) = 1) (ng : (∑ i, g i) = 1)
    (asym : ∃ i, f i ≠ f (r i)) :
    (∀ i j, twin r f p i j = twin r g q i j) ↔
      (f=g ∧ p=q) ∨ ((∀ i, g i=f (r i)) ∧ q=1-p) := by
  have marg (u : I → ℝ) (t : ℝ) (norm : (∑ i,u i)=1) (i : I) :
      (∑ j,twin r u t i j)=(1-t)*u i+t*u (r i) := by
    simp only [twin,sum_add_distrib,← mul_sum,Equiv.sum_comp r u,norm,mul_one]
  constructor
  · intro obs
    have one i : (1-p)*f i+p*f (r i)=(1-q)*g i+q*g (r i) := by
      rw [← marg f p nf,← marg g q ng]; exact sum_congr rfl (fun j _ ↦ obs i j)
    have sum i : f i+f (r i)=g i+g (r i) := by
      have h := one (r i); rw [ir] at h; linear_combination one i+h
    have prod i j : (f i-f (r i))*(f j-f (r j))=(g i-g (r i))*(g j-g (r j)) := by
      have a := obs i j; have b := obs (r i) j; have c := obs i (r j); have d := obs (r i) (r j)
      simp only [twin,ir i,ir j] at a b c d; linear_combination a-b-c+d
    obtain ⟨i,ne⟩ := asym; have sq := prod i i
    have fact : (f i-f (r i)-(g i-g (r i)))*(f i-f (r i)+(g i-g (r i)))=0 := by
      linear_combination sq
    rcases mul_eq_zero.mp fact with h|h
    · have eq : f=g := by
        funext j; have diff : f j-f (r j)=g j-g (r j) := by
          apply mul_left_cancel₀ (sub_ne_zero.mpr ne); linear_combination prod i j-(g j-g (r j))*h
        linarith only [diff,sum j]
      subst g; left; refine ⟨rfl,?_⟩; apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
      linear_combination -one i
    · have eq j : g j=f (r j) := by
        have diff : f j-f (r j)=-(g j-g (r j)) := by
          apply mul_left_cancel₀ (sub_ne_zero.mpr ne); linear_combination prod i j+(g j-g (r j))*h
        linarith only [diff,sum j]
      right; refine ⟨eq,?_⟩; apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
      have a := one i; rw [eq,eq,ir] at a; linear_combination -a
  · rintro (⟨rfl,rfl⟩|⟨eq,rfl⟩) i j
    · rfl
    · simp only [twin,eq,ir i,ir j]; ring

end MathlibExt.Probability.CommonArrowEdgePairFibers
