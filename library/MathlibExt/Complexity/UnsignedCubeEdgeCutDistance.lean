/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Unsigned cube-edge differences distinguish sign patterns by a weighted cut cost.**
Fix a real table and change its sign on a set of vertices. On any selected list of distinct
directed cube edges the squared change in absolute-difference readings totals four times
the sum of the smaller squared endpoint magnitude over the crossing edges. If no vertex
value vanishes, the readings together with the vertex magnitudes identify the table up to
one global sign precisely when every nontrivial vertex cut crosses a selected edge.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.14, p. 62, asks for contraction of a coordinate difference
under absolute value. The exact squared distance between unsigned edge measurements after
changing a pattern of vertex signs, and the connectivity obstruction to recovery, are proved
here. -/
theorem unsigned_cube_edge_cut_distance {n : ℕ} (f : BoolCube n → ℝ)
    (edges : Finset (BoolCube n × Fin n)) :
    let endp := fun e : BoolCube n × Fin n => flipCoord e.1 e.2
    let read := fun (h : BoolCube n → ℝ) e => |h e.1-h (endp e)|
    let sw := fun (A : Finset (BoolCube n)) x => if x∈A then -f x else f x
    let cut := fun (A : Finset (BoolCube n)) => edges.filter fun e => ¬ (e.1∈A ↔ endp e∈A)
    (∀ A,(∑ e∈edges,(read (sw A) e-read f e)^2)=∑ e∈cut A,4*min (f e.1^2) (f (endp e)^2)) ∧
      ((∀ x,f x≠0) → ((∀ g : BoolCube n → ℝ,(∀ x,|g x|=|f x|) →
        (∀ e∈edges,read g e=read f e) → g=f ∨ g=fun x => -f x) ↔
        ∀ A : Finset (BoolCube n),A≠∅ → A≠univ → (cut A).Nonempty)) := by
  classical
  intro endp read sw cut
  have scalar (a b : ℝ) : (|a+b|-|a-b|)^2=4*min (a^2) (b^2) := by
    have pr : |a+b| *|a-b|=|a^2-b^2| := by rw [←abs_mul]; congr 1; ring
    rcases le_total (a^2) (b^2) with le|le
    · rw [min_eq_left le]; rw [abs_of_nonpos (sub_nonpos.mpr le)] at pr
      nlinarith only [sq_abs (a+b),sq_abs (a-b),pr]
    · rw [min_eq_right le]; rw [abs_of_nonneg (sub_nonneg.mpr le)] at pr
      nlinarith only [sq_abs (a+b),sq_abs (a-b),pr]
  have single A e : (read (sw A) e-read f e)^2=
      if ¬ (e.1∈A ↔ endp e∈A) then 4*min (f e.1^2) (f (endp e)^2) else 0 := by
    dsimp only [read,sw]; by_cases l : e.1∈A <;> by_cases r : endp e∈A
    · simp only [l,r,ite_true,not_true_eq_false,ite_false,iff_self]
      rw [show -f e.1- -f (endp e)= -(f e.1-f (endp e)) by ring,abs_neg,sub_self]
      norm_num
    · simp only [l,r,ite_true,ite_false,true_iff,not_false_eq_true]
      rw [show -f e.1-f (endp e)= -(f e.1+f (endp e)) by ring,abs_neg]
      exact scalar _ _
    · simpa [l,r] using scalar (f e.1) (f (endp e))
    · simp [l,r]
  have cost A : (∑ e∈edges,(read (sw A) e-read f e)^2)=
      ∑ e∈cut A,4*min (f e.1^2) (f (endp e)^2) := by
    simp_rw [single]; rw [←sum_filter]
  refine ⟨cost,?_⟩; intro nonzero
  have zero A : (∀ e∈edges,read (sw A) e=read f e) ↔ ¬(cut A).Nonempty := by
    constructor
    · intro eq ⟨e,he⟩; have ce := single A e
      rw [eq _ (mem_filter.mp he).1,sub_self,zero_pow (by decide : 2≠0),
        ite_eq_left (mem_filter.mp he).2] at ce
      have both := lt_min (sq_pos_of_ne_zero (nonzero e.1)) (sq_pos_of_ne_zero (nonzero (endp e)))
      linarith
    · intro miss e he
      have side : e.1∈A ↔ endp e∈A := by
        by_contra m; exact miss ⟨e,mem_filter.mpr ⟨he,m⟩⟩
      have v := single A e; rw [ite_eq_right (not_not_intro side)] at v
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp v)
  constructor
  · intro identify A ne full; by_contra empty
    have fullmag x : |sw A x|=|f x| := by by_cases mem : x∈A <;> simp [sw,mem]
    rcases identify (sw A) fullmag ((zero A).mpr empty) with eq|eq
    · obtain ⟨z,mem⟩ := nonempty_iff_ne_empty.mpr ne; have same := congrFun eq z
      have e : -f z=f z := by simpa [sw,mem] using same
      exact nonzero z (by linarith only [e])
    · obtain ⟨z,mem⟩ : ∃ z,z∉A := by by_contra! h; exact full (eq_univ_of_forall h)
      have same := congrFun eq z
      have e : f z= -f z := by simpa [sw,mem] using same
      exact nonzero z (by linarith only [e])
  · intro conn g mag eq; let A := univ.filter fun x => g x= -f x
    have rep : sw A=g := by
      funext x; rcases abs_eq_abs.mp (mag x) with pos|neg
      · by_cases mem : x∈A
        · rw [show sw A x= -f x from ite_eq_left mem]; exact ((mem_filter.mp mem).2).symm
        · simp [sw,mem,pos]
      · have mem : x∈A := mem_filter.mpr ⟨mem_univ _,neg⟩; simp [sw,mem,neg]
    have miss := (zero A).mp (rep ▸ eq)
    by_cases e : A=∅
    · left; rw [←rep]; funext x; simp [sw,e]
    · have fA : A=univ := by by_contra bad; exact miss (conn A e bad)
      right; rw [←rep]; funext x; simp [sw,fA]

end BooleanCube
