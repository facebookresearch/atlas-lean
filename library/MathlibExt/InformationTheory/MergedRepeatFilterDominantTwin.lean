/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Merging two labels leaves at most one possible rival after partly suppressing repeats.**
In a finite population draw twice independently from the same positive law. Keep unequal
pairs; conditional on any equal pair, discard with the same probability $d\in(0,1)$ in both
audits. Report the first label of each retained pair.
Use masses multiplied by the discard fraction: they are all positive and sum to less than
one. In these units the unnormalized report weight of mass $z$ is $z(1-z)$. Audit again
after merging two named labels of masses $a,b$, with at least one unchanged label. Each
histogram loses its own normalization. Matching both audits forces the same two merged
masses and the same weights before normalization. Either all other scaled masses agree,
or just one is reflected from $z$ to $1-z$. Its original mass must exceed half the total,
so there is at most one possible alternative. All comparisons below are between positive
fits of total strictly below one. Their real comparison scales are not assumed known.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise II.5, p. 266, considers a finite-alphabet source.
Proved here: the ambiguity left by two separately normalized repeat-suppression surveys.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem merged_repeat_filter_dominant_twin {I : Type*} [Fintype I] [Nonempty I]
    (a b A B : ℝ) (x y : I → ℝ) (g h : ℝ) (positive : 0 < a ∧ 0 < b ∧ 0 < A ∧ 0 < B)
    (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i)
    (budget : a + b + ∑ i, x i < 1 ∧ A + B + ∑ i, y i < 1) :
    let f := fun z : ℝ => z*(1-z)
    (f A=g*f a ∧ f B=g*f b ∧ (∀ i,f (y i)=g*f (x i)) ∧ f (A+B)=h*f (a+b) ∧
      (∀ i,f (y i)=h*f (x i))) ↔
      A=a ∧ B=b ∧ g=1 ∧ h=1 ∧ (y=x ∨ ∃ j,a+b+∑ i,x i<2*x j ∧
        y j=1-x j ∧ ∀ i,i≠j → y i=x i) := by
  classical
  intro f; obtain ⟨ap,bp,Ap,Bp⟩ := positive; obtain ⟨bx,by'⟩ := budget
  have sx : 0≤∑ i,x i := sum_nonneg fun i _ => (px i).le
  have sy : 0≤∑ i,y i := sum_nonneg fun i _ => (py i).le
  have single (z : I → ℝ) (pos : ∀ i,0<z i) i : z i≤∑ j,z j :=
    single_le_sum (f:=z) (fun j _ => (pos j).le) (mem_univ i)
  constructor
  · rintro ⟨ha,hb,hx,hab,hy⟩; let u : I := Classical.choice ‹Nonempty I›
    have pu : 0<f (x u) := mul_pos (px u) (by linarith only [bx,ap,bp,single x px u])
    have same : g=h := mul_right_cancel₀ pu.ne' ((hx u).symm.trans (hy u))
    subst h; dsimp only [f] at ha hb hab
    have ab : A*B=g*(a*b) := by linear_combination (ha+hb-hab)/2
    have ea : b*(1-A)=B*(1-a) := by
      apply mul_left_cancel₀ Ap.ne'; linear_combination b*ha-(1-a)*ab
    have eb : a*(1-B)=A*(1-b) := by
      apply mul_left_cancel₀ Bp.ne'; linear_combination a*hb-(1-b)*ab
    have star : (A-a)*(1-a-b)=0 := by linear_combination a*ea-(1-a)*eb
    have Aa := sub_eq_zero.mp ((mul_eq_zero.mp star).resolve_right (by linarith only [bx,sx]))
    subst A; have Bb : B=b := by linarith only [mul_left_cancel₀ ap.ne' eb]
    subst B; have gain : g=1 := by
      apply mul_right_cancel₀ (mul_pos ap bp).ne'; linarith only [ab]
    subst g; refine ⟨rfl,rfl,rfl,rfl,?_⟩; by_cases eq : y=x; · exact Or.inl eq
    obtain ⟨j,ne⟩ : ∃ j,y j≠x j := by by_contra! all; exact eq (funext all)
    have refl i (hn : y i≠x i) : y i=1-x i := by
      have hit := hx i; dsimp only [f] at hit
      have z : (y i-x i)*(1-x i-y i)=0 := by linear_combination hit
      linarith only [(mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr hn)]
    have two (z : I → ℝ) (pos : ∀ i,0<z i) i (ij : i≠j) : z i+z j≤∑ l,z l := by
      have bound := sum_le_sum_of_subset_of_nonneg (s:=({i,j}:Finset I)) (t:=univ)
        (subset_univ _) (fun l _ _ => (pos l).le)
      simpa [ij] using bound
    have others i (ij : i≠j) : y i=x i := by
      by_contra different
      linarith only [bx,by',ap,bp,two x px i ij,two y py i ij,refl i different,refl j ne]
    have diff : (∑ i,y i)-(∑ i,x i)=1-2*x j := by
      rw [←sum_sub_distrib]; calc
        _ = ∑ i : I,if i=j then 1-2*x j else 0 := by
          apply sum_congr rfl; intro i _; by_cases e : i=j
          · subst i; simp only [ite_true]; linarith only [refl j ne]
          · simp [e,others i e]
        _ = _ := by simp
    exact Or.inr ⟨j,by linarith only [diff,by'],refl j ne,others⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rival⟩; have h i : f (y i)=f (x i) := by
      rcases rival with rfl|⟨j,_,atj,rest⟩; · rfl
      by_cases eq : i=j
      · subst i; rw [atj]; dsimp only [f]; ring
      · rw [rest i eq]
    exact ⟨by ring,by ring,fun i => by rw [one_mul,h],by ring,fun i => by rw [one_mul,h]⟩

end InformationTheory
