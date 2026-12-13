/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic

/-!
# Common symbol rotations and private replacements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative distance using coordinate disagreement. This
latent common rotation and independent replacement observation model is derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.RotatedAlphabetPrivateReplacement

/-- **Chance of agreement after a common rotation and private uniform replacements.**
Let $u$ be the reciprocal alphabet size and $s,t$ the probabilities that two distinct
sites keep rather than replace their rotated letters. The keep decisions of the two sites
are independent of each other and of the common shift. A site that replaces its letter draws
a fresh letter, uniform on the alphabet and independent of everything else. If either replaces
its letter, the agreement chance is $u$. Otherwise equality of the underlying
letters is preserved by the common rotation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures coordinate disagreement. The common-rotation and
private-replacement pair comparison is defined here. -/
def agree {A : Type*} [DecidableEq A] (u s t : ℝ) (x y : A) :=
  u+s*t*((if x=y then 1 else 0)-u)

/-- **Equality and named marginals identify the word modulo periods of the shift law.**
There are at least three sites, the uniform atom is strictly between zero and
one, and all keep probabilities are positive. Compare pair agreements between
distinct sites and every named marginal. These identify the keep probabilities,
the partition into equal letters, and a translate of the shift law. Relative to
one anchor’s displacement, every other site can move only by a period of that
law. Conversely those conditions suffice. The additive group formulation covers
cyclic alphabets without choosing a numeric encoding.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan studies finite-alphabet words and coordinate discrepancies.
The ambiguity classification for one shared symbol rotation and private replacements is derived
here. -/
theorem identify {I A : Type*} [AddCommGroup A] [DecidableEq A] (x X : I → A) (p P : A → ℝ)
    (s S : I → ℝ) (u : ℝ) (o : I) (uniform : u ∈ Set.Ioo (0 : ℝ) 1)
    (live : ∀ i, 0 < s i ∧ 0 < S i) (three : ∀ i : I, ∃ j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k) :
    let marginal := fun (w : I → A) (q : A → ℝ) (t : I → ℝ) i z ↦ u+t i*(q (z-w i)-u)
    let d := fun i ↦ X i-x i
    ((∀ i j,i≠j → agree u (s i) (s j) (x i) (x j)=agree u (S i) (S j) (X i) (X j)) ∧
      (∀ i z,marginal x p s i z=marginal X P S i z)) ↔
      s=S ∧ (∀ i j,x i=x j ↔ X i=X j) ∧ (∀ z,P z=p (z+d o)) ∧
        ∀ i z,p (z+(d i-d o))=p z := by
  classical
  intro marginal d; constructor
  · rintro ⟨pair,obs⟩
    have sign (a b : A) (g h : ℝ) (pg : 0<g) (ph : 0<h) :
        u<agree u g h a b ↔ a=b := by
      by_cases e : a=b
      · simp only [agree,e,ite_true,iff_true]
        linarith only [mul_pos (mul_pos pg ph) (sub_pos.mpr uniform.2)]
      · simp only [agree,ite_eq_right e,zero_sub]; constructor
        · intro gt; exfalso; nlinarith only [gt,mul_pos (mul_pos pg ph) uniform.1]
        · intro eq; exact (e eq).elim
    have same i j : x i=x j ↔ X i=X j := by
      by_cases h : i=j
      · subst j; simp
      · rw [←sign _ _ _ _ (live i).1 (live j).1,←sign _ _ _ _ (live i).2 (live j).2,pair i j h]
    have prod i j (h : i≠j) : s i*s j=S i*S j := by
      have v := pair i j h; dsimp only [agree] at v; by_cases e : x i=x j
      · rw [ite_eq_left e,ite_eq_left ((same i j).mp e)] at v
        exact mul_right_cancel₀ (sub_pos.mpr uniform.2).ne' (add_left_cancel v)
      · rw [ite_eq_right e,ite_eq_right (fun l ↦ e ((same i j).mpr l))] at v
        exact mul_right_cancel₀ (sub_ne_zero.mpr uniform.1.ne) (add_left_cancel v)
    have es : s=S := by
      funext i; obtain ⟨j,k,h,l,r⟩ := three i
      apply (pow_left_inj₀ (live i).1.le (live i).2.le (by decide : 2≠0)).mp
      apply mul_right_cancel₀ (mul_pos (live j).1 (live k).1).ne'
      linear_combination s i*s j*(prod i k l)+S i*S k*(prod i j h)-(S i)^2*(prod j k r)
    subst S
    have named i z : P z=p (z+d i) := by
      have h := obs i (z+X i); dsimp only [marginal] at h; rw [add_sub_cancel_right] at h
      have v := mul_left_cancel₀ (live i).1.ne' (add_left_cancel h)
      rw [show z+d i=z+X i-x i by dsimp only [d]; abel]; linarith only [v]
    refine ⟨rfl,same,named o,?_⟩; intro i z
    have h := (named i (z-d o)).symm.trans (named o (z-d o))
    rwa [show z-d o+d i=z+(d i-d o) by abel,sub_add_cancel] at h
  · rintro ⟨rfl,same,law,period⟩; constructor
    · intro i j _; simp only [agree,same i j]
    · intro i z; dsimp only [marginal]; rw [law]
      have h := period i (z-X i+d o)
      have eq : z-X i+d o+(d i-d o)=z-x i := by dsimp only [d]; abel
      rw [eq] at h; rw [h]

end MathlibExt.InformationTheory.RotatedAlphabetPrivateReplacement
