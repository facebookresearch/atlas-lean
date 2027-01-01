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
# No self-pair baseline for a noisy oracle ruler

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an oracle average. The oracle here has
a private independent noise variance at each address and reports only pairwise squared gaps.
-/

@[expose] public section
namespace MathlibExt.Probability.PrivateNoiseOracleGapRuler

/-- **Expected squared disagreement of two distinct noisy oracle replies.** The
underlying means are $x,y$. Each centered readout noise is independent of the
other and has its own variance, here $a,b$. Thus the noise surcharges add even
when the two underlying scores happen to be equal. There is no self-pair meter.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an oracle mean. This experiment
instead compares two distinct noisy addresses without a direct mean or variance reading. -/
def gap (x y a b : ℝ) := (x-y)^2+a+b

/-- **Five distinct score levels separate geometry from private variance surcharges.**
The reference table contains five addresses with pairwise distinct scores.
All off-diagonal bills determine every surcharge and the entire real score
vector up to a common translation and sign. The algebra allows unrestricted
real surcharges. Even strictly positive variances at four distinct levels can
produce a different ruler not related by translation or reflection.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan considers averages of oracle answers. The
five-level separation and four-level failure for this noisy pair assay are proved here. -/
theorem identify {I : Type*} (x X v V : I → ℝ) (t : Fin 5 → I)
    (distinct : Function.Injective (fun j ↦ x (t j))) :
    ((∀ i j,i≠j → gap (x i) (x j) (v i) (v j)=gap (X i) (X j) (V i) (V j)) ↔
      v=V ∧ ∃ s c : ℝ,(s=1 ∨ s= -1) ∧ ∀ i,X i=s*x i+c) ∧
      (let a := (![1,2,3,6] : Fin 4 → ℝ); let b := (![6,3,2,1] : Fin 4 → ℝ)
       let w := (![1,13,9,21] : Fin 4 → ℝ)
       (∀ i j,i≠j → gap (a i) (a j) 11 11=gap (b i) (b j) (w i) (w j)) ∧
       ¬∃ s c : ℝ,(s=1 ∨ s= -1) ∧ ∀ i,b i=s*a i+c) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro read
    have neq {i j : Fin 5} (ne : i≠j) : t i≠t j := fun eq ↦ ne (distinct (congrArg x eq))
    have cross i j k l (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) :
        (X i-X j)*(X k-X l)=(x i-x j)*(x k-x l) := by
      have a := read i k ik; have b := read i l il; have c := read j k jk; have d := read j l jl
      dsimp only [gap] at a b c d; linear_combination (a-b-c+d)/2
    let a := t 0; let b := t 1; let c := t 2; let d := t 3; let e := t 4
    have nd : x d-x e≠0 := sub_ne_zero.mpr (distinct.ne (by decide : (3:Fin 5)≠4))
    have nb : x b-x a≠0 := sub_ne_zero.mpr (distinct.ne (by decide : (1:Fin 5)≠0))
    have nc : x c-x a≠0 := sub_ne_zero.mpr (distinct.ne (by decide : (2:Fin 5)≠0))
    have nbc : x b-x c≠0 := sub_ne_zero.mpr (distinct.ne (by decide : (1:Fin 5)≠2))
    have core := cross b a d e
      (neq (by decide)) (neq (by decide)) (neq (by decide)) (neq (by decide))
    have den : X d-X e≠0 := fun hz ↦ mul_ne_zero nb nd (core ▸ by rw [hz,mul_zero])
    let s := (x d-x e)/(X d-X e)
    have ns : s≠0 := div_ne_zero nd den
    have fit i (id : i≠d) (ie : i≠e) : X i-X a=s*(x i-x a) := by
      have z := cross i a d e id ie (neq (by decide)) (neq (by decide))
      dsimp only [s]
      field_simp
      linear_combination z
    have B := fit b (neq (by decide)) (neq (by decide))
    have C := fit c (neq (by decide)) (neq (by decide))
    have back i (ib : i≠b) (ic : i≠c) : s*(X i-X a)=x i-x a := by
      have z := cross i a b c ib ic (neq (by decide)) (neq (by decide))
      have eq : X b-X c=s*(x b-x c) := by linarith only [B,C]
      rw [eq] at z; apply mul_right_cancel₀ nbc; linear_combination z
    have D := back d (neq (by decide)) (neq (by decide))
    have E := back e (neq (by decide)) (neq (by decide))
    have db := cross d b c a
      (neq (by decide)) (neq (by decide)) (neq (by decide)) (neq (by decide))
    rw [C] at db
    have b' : s*(X b-X a)=x b-x a := by
      apply mul_right_cancel₀ nc
      linear_combination (x c-x a)*D-db
    have sq : s*s=1 := by apply mul_right_cancel₀ nb; linear_combination b'-s*B
    have sign : s=1 ∨ s= -1 := by
      have z : (s-1)*(s+1)=0 := by linear_combination sq
      rcases mul_eq_zero.mp z with h|h <;> grind
    have all i : X i=s*x i+(X a-s*x a) := by
      by_cases id : i=d
      · subst i; rcases sign with h|h <;> rw [h] at D ⊢ <;> linarith only [D]
      by_cases ie : i=e
      · subst i; rcases sign with h|h <;> rw [h] at E ⊢ <;> linarith only [E]
      linarith only [fit i id ie]
    have fees i j (ij : i≠j) : v i+v j=V i+V j := by
      have z := read i j ij; dsimp only [gap] at z; rw [all i,all j] at z
      rcases sign with h|h <;> rw [h] at z <;> linear_combination z
    have A : v a=V a := by
      linarith only [fees a b (neq (by decide)),fees b c (neq (by decide)),
        fees a c (neq (by decide))]
    refine ⟨funext fun i ↦ ?_,s,X a-s*x a,sign,all⟩
    by_cases eq : i=a
    · simpa only [eq] using A
    · linarith only [fees i a eq,A]
  · rintro ⟨rfl,s,c,h,fit⟩ i j _; rw [fit i,fit j]; rcases h with rfl|rfl <;> dsimp [gap] <;> ring
  · intro a b w; constructor
    · intro i j ne; fin_cases i <;> fin_cases j <;> norm_num [a,b,w,gap] at *
    · rintro ⟨s,c,h,eq⟩; have a₀ := eq 0; have a₁ := eq 1
      rcases h with rfl|rfl <;> norm_num [a,b] at a₀ a₁ <;> linarith

end MathlibExt.Probability.PrivateNoiseOracleGapRuler
