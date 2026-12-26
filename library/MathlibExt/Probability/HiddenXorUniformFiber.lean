/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

/-!
# Uniform XOR observations under a hidden sample count

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §3.6, Problem 3.5(2), p. 75. Vadhan’s exercise asks for a lower
bound on binary pairwise independent families. The cube-density classification for a hidden
number of draws is local.
-/

@[expose] public section

namespace MathlibExt.Probability.HiddenXorUniformFiber
open BooleanCube Finset

/-- **Candidate cube density indexed by a set of parity tests.**
Subtract $d$ times the sum of the selected Walsh signs from the constant density one.
Densities are measured relative to the uniform cube law. Only nonempty parity tests
will be selected in the classification, so their contributions do not change the mean.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §3.6, Problem 3.5(2), p. 75. Vadhan hints at orthogonal sign
vectors in a binary independence exercise. The candidate densities for the hidden sample count
are defined here. -/
noncomputable def candidate {n : ℕ} (d : ℝ) (T : Finset (Finset (Fin n))) (x : BoolCube n) :=
  1-d*∑ S∈T,cubeChi n S x

private theorem transform {n : ℕ} (d : ℝ) (T : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    boolFourierCoeff n (candidate d T) S=(if S=∅ then 1 else 0)-(if S∈T then d else 0) := by
  classical
  let c := fun A : Finset (Fin n) ↦ (if A=∅ then (1:ℝ) else 0)-(if A∈T then d else 0)
  have expand : candidate d T = fun x ↦ ∑ A,c A*cubeChi n A x := by
    funext x; dsimp [candidate,c]; simp only [sub_mul,ite_mul,zero_mul,one_mul,sum_sub_distrib]
    simp [←mul_sum]
  rw [expand,boolFourierCoeff_sum_mul_cubeChi]

private theorem bound {n : ℕ} (T : Finset (Finset (Fin n))) (x : BoolCube n) :
    (∑ S∈T,cubeChi n S x)≤T.card := by
  have h (S : Finset (Fin n)) : cubeChi n S x≤1 := by
    rcases cubeChi_eq_one_or_neg_one S x with z|z <;> linarith
  simpa using sum_le_sum (s := T) (fun s _ ↦ h s)

/-- **Uniformity with a hidden one-or-two sample count has a sharp parity budget.**
Independently of the data, output one draw with probability $d/(1+d)$ and otherwise
the coordinatewise sign product of two independent draws from the same cube density,
where $d>0$. A nonnegative density of mean one gives uniform output exactly when it
is the candidate of a unique set of nonempty parity tests of size at most $1/d$.
Thus any such subset works, not just linear spaces of parities. A candidate under
budget vanishes at a point exactly if the budget is saturated and every selected sign
is positive there. No regularity or independence of the input coordinates is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §3.6, Problem 3.5(2), p. 75. Vadhan asks for lower bounds on
binary pairwise independent families and hints at orthogonal signs. The uniform-output fiber of
the hidden sample count is proved here. -/
theorem uniformFiber (n : ℕ) (d : ℝ) (pd : 0 < d) (f : BoolCube n → ℝ) :
    ((∀ x,0≤f x) ∧ boolFourierCoeff n f ∅=1 ∧
      (∀ x,d*f x+boolConv f f x=d+1) ↔
      ∃! T : Finset (Finset (Fin n)), ∅∉T ∧ d*T.card≤1 ∧ f=candidate d T) ∧
    (∀ T : Finset (Finset (Fin n)), d*T.card≤1 → ∀ x, candidate d T x=0 ↔
      d*T.card=1 ∧ ∀ S∈T,cubeChi n S x=1) := by
  classical
  have coeff (g : BoolCube n → ℝ) (S : Finset (Fin n)) :
      boolFourierCoeff n (fun x ↦ d*g x+boolConv g g x) S =
        d*boolFourierCoeff n g S+(boolFourierCoeff n g S)^2 := by
    rw [boolFourierCoeff_add,boolFourierCoeff_const_mul,boolFourierCoeff_boolConv,pow_two]
  constructor
  · constructor
    · rintro ⟨pos,mean,uniform⟩
      let c := boolFourierCoeff n f
      have choices (S) (ne : S≠∅) : c S=0 ∨ c S= -d := by
        have z := coeff f S; rw [funext uniform,boolFourierCoeff_const,ite_eq_right ne] at z
        have p : c S*(c S+d)=0 := by dsimp [c]; linarith only [z]
        exact (mul_eq_zero.mp p).imp_right (fun h ↦ by linarith)
      let T := univ.filter (fun S ↦ S≠∅ ∧ c S= -d)
      have away : ∅∉T := by simp [T]
      have eq : f=candidate d T := by
        apply boolFourierCoeff_injective; funext S; rw [transform]; by_cases empty : S=∅
        · subst S; simp [mean,away]
        · rcases choices S empty with zero|neg
          · have out : S∉T := by simp [T,zero,pd.ne']
            change c S=_; simp [empty,out,zero]
          · change c S=_; simp [T,empty,neg]
      have size : d*T.card≤1 := by
        have h := pos (fun _ ↦ true); rw [eq] at h; simp [candidate,cubeChi] at h; linarith
      refine ⟨T,⟨away,size,eq⟩,?_⟩
      rintro U ⟨no,_,fit⟩; ext S; by_cases e : S=∅
      · subst S; simp [away,no]
      · have hSn : S.Nonempty := Finset.ne_empty_iff_nonempty.mp e
        have cf : c S = if S∈U then -d else 0 := by
          dsimp only [c]; rw [fit,transform]; split_ifs <;> grind
        by_cases mem : S∈U <;> simp [T,hSn,cf,mem,pd.ne']
    · rintro ⟨T,⟨no,sz,rfl⟩,_⟩
      refine ⟨fun x ↦ ?_,by rw [transform]; simp [no],?_⟩
      · dsimp [candidate]; linarith only [mul_le_mul_of_nonneg_left (bound T x) pd.le,sz]
      · have eq : (fun x ↦ d*candidate d T x+boolConv (candidate d T) (candidate d T) x) =
            (fun _ ↦ d+1) := by
          apply boolFourierCoeff_injective; funext S; rw [coeff,transform,boolFourierCoeff_const]
          by_cases emp : S=∅
          · subst S; simp [no]
          · by_cases sel : S∈T <;> simp [emp,sel]; ring
        exact congrFun eq
  · intro T sz x; constructor
    · intro z; dsimp [candidate] at z
      have e : (∑ S∈T,cubeChi n S x)=(T.card:ℝ) := by
        apply le_antisymm (bound T x); by_contra! low
        linarith only [mul_lt_mul_of_pos_left low pd,z,sz]
      refine ⟨by linarith only [e ▸ z],?_⟩
      apply (sum_eq_sum_iff_of_le (s := T) (g := fun _ ↦ (1:ℝ)) ?_).1 (by simpa using e)
      intro S _; rcases cubeChi_eq_one_or_neg_one S x with h|h <;> linarith
    · rintro ⟨sz',same⟩; dsimp [candidate]
      have h := sum_congr (s₁ := T) rfl same; simp only [sum_const,nsmul_eq_mul,mul_one] at h
      rw [h,sz',sub_self]

end MathlibExt.Probability.HiddenXorUniformFiber
