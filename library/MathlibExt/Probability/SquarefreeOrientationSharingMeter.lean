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
# Intermittently shared orientation on a walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan describes a walk by successive transitions. Symmetrizing segment directions
before reading a Fourier component introduces an intermittent shared direction here.
-/

@[expose] public section
namespace MathlibExt.Probability.SquarefreeOrientationSharingMeter

/-- **Real component of a four-segment product under intermittent common orientation.**
Segment $i$ has complex Fourier response with real part $a_i$ and signed
imaginary part $b_i$. A common fair direction is used on the whole route
with probability $r$; otherwise each direction is independently fair. A
reversal conjugates the response. On the common branch the real component
contains six pair monomials with coefficient $-1$ and a fourth-order monomial with
coefficient $+1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan composes transitions over walk segments. Reversing the segment directions
under a mixture of common and independent choices is modeled here. -/
noncomputable def meter {I : Type*} (a b : I → ℝ) (r : ℝ) (i j k l : I) :=
  a i*a j*a k*a l-r*(b i*b j*a k*a l+b i*b k*a j*a l+b i*b l*a j*a k+
    b j*b k*a i*a l+b j*b l*a i*a k+b k*b l*a i*a j)+r*b i*b j*b k*b l

/-- **Four live distinct segments break the scale ambiguity of unoriented routes.**
Real parts are supplied and the same in both fits. The sharing probabilities
are strictly positive (at most one for the probabilistic interpretation).
Four named segments are pairwise distinct and their reference imaginary
parts nonzero. For every distinct pair read its real product, equivalently
$r b_i b_j$ after subtracting from the product of known real parts. Just one
additional four-segment meter on the named quartet identifies the common
probability and all imaginary parts up to simultaneous conjugation. Pair
products alone allow a common rescaling. Even the real three-segment meters
contain only those same pair terms.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan uses walks to describe repeated random transitions. The proof here
distinguishes common direction from private reversals using a route with four distinct segments. -/
theorem classify {I : Type*} (a b B : I → ℝ) (r R : ℝ) (p q u v : I)
    (prob : 0 < r ∧ 0 < R) (diff : p ≠ q ∧ p ≠ u ∧ p ≠ v ∧ q ≠ u ∧ q ≠ v ∧ u ≠ v)
    (live : b p * b q * b u * b v ≠ 0) :
    let pair := fun r (b : I → ℝ) i j ↦ r*b i*b j
    let triple := fun r b i j k ↦ a i*a j*a k-pair r b i j*a k-pair r b i k*a j-pair r b j k*a i
    (((∀ i j,i≠j → pair r b i j=pair R B i j) ∧ meter a b r p q u v=meter a B R p q u v) ↔
      r=R ∧ (B=b ∨ B=fun i ↦ -b i)) ∧
      ∀ s : ℝ,s≠0 → let C := fun i ↦ s*b i; let t := r/s^2
        (∀ i j,pair r b i j=pair t C i j) ∧ ∀ i j k,triple r b i j k=triple t C i j k := by
  intro pair triple; rcases diff with ⟨pq,pu,pv,qu,qv,uv⟩
  have bp : b p≠0 := fun h ↦ live (by rw [h]; ring)
  have bq : b q≠0 := fun h ↦ live (by rw [h]; ring)
  have bu : b u≠0 := fun h ↦ live (by rw [h]; ring)
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨h,obs⟩; dsimp [pair] at h
    have four : r*(b p*b q*b u*b v)=R*(B p*B q*B u*B v) := by
      unfold meter at obs
      linear_combination obs+a u*a v*h p q pq+a q*a v*h p u pu+a q*a u*h p v pv+a p*a v*h q u
          qu+a p*a u*h q v qv+a p*a q*h u v uv
    have prod := congrArg₂ (·*·) (h p q pq) (h u v uv)
    have rr : r=R := by
      apply mul_right_cancel₀ (mul_ne_zero prob.1.ne' live)
      linear_combination prod-R*four
    subst R
    have h' i j (ne : i≠j) : b i*b j=B i*B j := by
      apply mul_left_cancel₀ prob.1.ne'
      linear_combination h i j ne
    have sq : (b p)^2=(B p)^2 := by
      apply mul_right_cancel₀ (mul_ne_zero bq bu)
      linear_combination congrArg₂ (·*·) (h' p q pq) (h' p u pu)-(B p)^2*h' q u qu
    refine ⟨rfl,?_⟩; rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with pos|neg
    · left; funext i; by_cases e : i=p
      · simpa only [e] using pos.symm
      · apply mul_right_cancel₀ bp; have z := h' i p e; rw [←pos] at z; exact z.symm
    · right; funext i; by_cases e : i=p
      · rw [e]; linarith only [neg]
      · apply mul_right_cancel₀ bp; have z := h' i p e; linear_combination z+B i*neg
  · rintro ⟨rfl,rfl|rfl⟩
    · exact ⟨fun _ _ _ ↦ rfl,rfl⟩
    · exact ⟨fun i j _ ↦ by dsimp [pair]; ring,by dsimp [meter]; ring⟩
  · intro s ns C t; have h i j : pair r b i j=pair t C i j := by dsimp [pair,t,C]; field_simp [ns]
    exact ⟨h,fun i j k ↦ by dsimp only [triple]; rw [h,h,h]⟩

end MathlibExt.Probability.SquarefreeOrientationSharingMeter
