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
# Invisible private offsets on swap contrasts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, second frequency moment, p. 76. Vadhan sketches frequency energy. We compare polarized
energies after named label transpositions when each participating label adds an unknown charge.
-/

@[expose] public section
namespace MathlibExt.Probability.PrivateSwapPedestalSupport
open Finset

/-- **Reported cross-total loss on swapping a named pair.** A transposition of one stream
decreases the sum of the two affected cross-total terms by the signed product of the two
differences. This is also the decrease in the full inner product when the sum exists.
Only distinct labels are queried, and both endpoint charges are added to the loss. The
stream entries and charges may be real.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, second frequency moment, p. 76. Vadhan sketches the energy of a frequency vector. This
relabeling experiment uses a polarized energy and two label-dependent offsets. -/
noncomputable def meter {I : Type*} (p q e : I → ℝ) (i j : I) :=
  (p i-p j)*(q i-q j)+e i+e j

private theorem nullRow (a b : Fin 4 → ℝ) : ∃ v : Fin 4 → ℝ,
    (∑ i,v i)=0 ∧ (∑ i,v i*a i)=0 ∧ (∑ i,v i*b i)=0 ∧ ∃ i,v i≠0 := by
  let x := fun i : Fin 3 ↦ a i.castSucc-a 3
  let y := fun i : Fin 3 ↦ b i.castSucc-b 3
  have lift (u : Fin 3 → ℝ) (h : ∑ i,u i*x i=0) (k : ∑ i,u i*y i=0) (j : Fin 3) (nz : u j≠0) :
      ∃ v : Fin 4 → ℝ,(∑ i,v i)=0 ∧ (∑ i,v i*a i)=0 ∧ (∑ i,v i*b i)=0 ∧ ∃ i,v i≠0 := by
    let v : Fin 4 → ℝ := ![u 0,u 1,u 2,-(u 0+u 1+u 2)]
    refine ⟨v,?_,?_,?_,?_⟩
    · simp [v,Fin.sum_univ_succ]
    · simp [Fin.sum_univ_succ,x] at h; simp [v,Fin.sum_univ_succ]; linear_combination h
    · simp [Fin.sum_univ_succ,y] at k; simp [v,Fin.sum_univ_succ]; linear_combination k
    · refine ⟨j.castSucc,?_⟩; fin_cases j <;> exact nz
  let c : Fin 3 → ℝ := ![x 1*y 2-x 2*y 1,x 2*y 0-x 0*y 2,x 0*y 1-x 1*y 0]
  by_cases nz : ∃ i,c i≠0
  · obtain ⟨i,h⟩ := nz; apply lift c _ _ i h <;> simp [c,Fin.sum_univ_succ] <;> ring
  push Not at nz
  have det i j : x i*y j=x j*y i := by
    have l := nz 0; have m := nz 1; have n := nz 2
    dsimp [c] at l m n; fin_cases i <;> fin_cases j <;> dsimp <;> linarith
  by_cases hx : ∃ i,x i≠0
  · obtain ⟨i,h⟩ := hx; let j : Fin 3 := i+1; have ne : i≠j := by fin_cases i <;> decide
    let u := fun k ↦ (if k=i then x j else 0)-(if k=j then x i else 0)
    apply lift u _ _ j (by simp [u,Ne.symm ne,h])
    · simpa [u,sub_mul,ite_mul,sum_sub_distrib] using sub_eq_zero.mpr (mul_comm (x j) (x i))
    · simpa [u,sub_mul,ite_mul,sum_sub_distrib] using sub_eq_zero.mpr (det i j).symm
  push Not at hx
  by_cases hy : ∃ i,y i≠0
  · obtain ⟨i,h⟩ := hy; let j : Fin 3 := i+1; have ne : i≠j := by fin_cases i <;> decide
    let u := fun k ↦ (if k=i then y j else 0)-(if k=j then y i else 0)
    apply lift u _ _ j (by simp [u,Ne.symm ne,h]) <;>
      simp [u,hx,sub_mul,ite_mul,sum_sub_distrib]; ring
  push Not at hy; apply lift (fun _ ↦ 1) _ _ 0 (by norm_num) <;> simp [hx, hy]

private theorem impossible (p q e P Q E : Fin 4 → ℝ)
    (obs : ∀ i j, i ≠ j → meter p q e i j = meter P Q E i j)
    (pos : ∀ i, i ≠ 3 → e i < E i) (last : e 3 ≤ E 3) : False := by
  obtain ⟨v,h0,h1,h2,j,nz⟩ := nullRow (fun i ↦ p i+q i) (fun i ↦ P i-Q i)
  let dot := fun f : Fin 4 → ℝ ↦ ∑ i,v i*f i
  have lin (f g : Fin 4 → ℝ) : (∑ i,∑ j,v i*v j*((f i-f j)*(g i-g j)))= -2*dot f*dot g := by
    dsimp [dot]; simp only [sum_mul,mul_sum]
    have z (h : Fin 4 → ℝ) : (∑ i,∑ j,v i*v j*(h i+h j))=0 := by
      simp_rw [show ∀ i j,v i*v j*(h i+h j)=(v i*h i)*v j+v i*(v j*h j) by intro i j; ring]
      simp only [sum_add_distrib,←mul_sum,←sum_mul,h0,mul_zero,zero_mul,zero_add]
    have a := z (fun i ↦ f i*g i); simp [Fin.sum_univ_succ] at a ⊢; linear_combination a
  have obs' i j : (p i-p j)*(q i-q j)-(P i-P j)*(Q i-Q j)=
      (E i-e i)+(E j-e j)-(if i=j then 2*(E i-e i) else 0) := by
    by_cases h : i=j
    · subst j; simp; ring
    · simp [h]; exact (by have a := obs i j h; dsimp [meter] at a; linarith only [a])
  have equal := sum_congr (s₁:=univ) rfl fun i _ ↦
    sum_congr (s₁:=univ) rfl fun j _ ↦ congrArg (v i*v j*·) (obs' i j)
  have z : (∑ i,∑ j,v i*v j*((E i-e i)+(E j-e j)))=0 := by
    have expand i j : v i*v j*((E i-e i)+(E j-e j))=(v i*(E i-e i))*v j+v i*(v j*(E j-e j)) := by
      ring
    simp_rw [expand]
    simp only [sum_add_distrib,←mul_sum,←sum_mul,h0,zero_mul,mul_zero,zero_add]
  have diff : (∑ i,(E i-e i)*(v i)^2)=dot p*dot q-dot P*dot Q := by
    have a := lin p q; have b := lin P Q
    have diag i : (∑ j,v i*v j*(if i=j then 2*(E i-e i) else 0))=2*((E i-e i)*(v i)^2) := by
      simp [mul_ite]; ring
    simp only [mul_sub,sum_sub_distrib] at equal a b diag
    simp_rw [diag] at equal; rw [←mul_sum] at equal
    linarith only [equal,a,b,z]
  have neg : dot p+dot q=0 := by simpa [dot,mul_add,sum_add_distrib] using h1
  have plus : dot P-dot Q=0 := by simpa [dot,mul_sub,sum_sub_distrib] using h2
  have all i : 0≤(E i-e i)*(v i)^2 := by
    apply mul_nonneg _ (sq_nonneg _); apply sub_nonneg.mpr
    by_cases h : i=3
    · simpa [h] using last
    · exact (pos i h).le
  have bound : (∑ i,(E i-e i)*(v i)^2)≤0 := by
    rw [diff]; have u := congrArg (dot p*·) neg; have w := congrArg (dot P*·) plus
    nlinarith only [u,w,sq_nonneg (dot p),sq_nonneg (dot P)]
  have zero := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ all i)).mp
    (le_antisymm bound (sum_nonneg (fun i _ ↦ all i)))
  have vanish i (h : i ≠ 3) : v i = 0 := by
    have a := zero i (mem_univ _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp a).resolve_left (sub_pos.mpr (pos i h)).ne')
  have a := vanish 0 (by decide); have b := vanish 1 (by decide); have c := vanish 2 (by decide)
  simp [Fin.sum_univ_succ,a,b,c] at h0; fin_cases j <;> contradiction

/-- **A fourth weakly shifted charge cannot accompany three strictly shifted ones.**
Two real stream-and-charge fits on the same finite or infinite label set agree
on all distinct-label swap readings. Choose any four different labels. If the
first three rival charges exceed the reference charges, the fourth must be
strictly lower. The sign-reversed implication holds as well. These bounds
allow six simultaneous strict changes: two explicit fits on six labels with
nonnegative charges have three increases and three decreases at the same time.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, second frequency moment, p. 76. Vadhan studies frequency sketches. The restriction on
private offset changes comes from agreement of named transposition readings. -/
theorem budget {I : Type*} (p q e P Q E : I → ℝ)
    (obs : ∀ i j, i ≠ j → meter p q e i j = meter P Q E i j) :
    (∀ a : Fin 4 ↪ I, (∀ j : Fin 3,e (a j.castSucc)<E (a j.castSucc)) → E (a 3)<e (a 3)) ∧
    (∀ a : Fin 4 ↪ I, (∀ j : Fin 3,E (a j.castSucc)<e (a j.castSucc)) → e (a 3)<E (a 3)) ∧
    (∃ p q e P Q E : Fin 6 → ℝ,(∀ i,0≤e i ∧ 0≤E i) ∧
      (∀ i j,i≠j → meter p q e i j=meter P Q E i j) ∧
      (∀ j : Fin 3,e (Fin.castLE (by decide) j)<E (Fin.castLE (by decide) j)) ∧
      ∀ j : Fin 3,E (Fin.natAdd 3 j)<e (Fin.natAdd 3 j)) := by
  have no (p q e P Q E : I → ℝ) (h : ∀ i j,i≠j → meter p q e i j=meter P Q E i j) (a : Fin 4 ↪ I)
      (u : ∀ j : Fin 3,e (a j.castSucc)<E (a j.castSucc)) : E (a 3)<e (a 3) := by
    by_contra! bad; apply impossible (p ∘ a) (q ∘ a) (e ∘ a) (P ∘ a) (Q ∘ a) (E ∘ a) _ _ bad
    · exact fun i j ne ↦ h _ _ (a.injective.ne ne)
    · intro i hi; fin_cases i <;> first | exact u 0 | exact u 1 | exact u 2 | contradiction
  refine ⟨no _ _ _ _ _ _ obs,no _ _ _ _ _ _ (fun i j h ↦ (obs i j h).symm),?_⟩
  refine ⟨![1,-1,-1,1,-1,-1],![1,-1,-1,-1,1,1],![0,0,0,2,6,3],
    ![0,2,-1,0,2,-1],![0,-2,1,0,2,-1],![2,6,3,0,0,0],?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i j ne; fin_cases i <;> fin_cases j <;> norm_num [meter] at *
  · intro j; fin_cases j <;> norm_num [Fin.castLE]
  · intro j; fin_cases j <;> norm_num [Fin.natAdd]

end MathlibExt.Probability.PrivateSwapPedestalSupport
