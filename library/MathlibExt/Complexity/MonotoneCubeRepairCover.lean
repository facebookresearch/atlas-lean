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

/-- **Weighted repairs of monotonicity cost exactly a minimum cover of the violations.**
For a zero-one labeling of a finite cube with nonnegative site weights, a marked set meets
every inverted comparable pair exactly when the unmarked labels have a monotone completion.
Then the upward closure of the retained ones and the complement of the downward closure of
the retained zeros give the least and greatest completions. The least weight of changed
labels is the least weight of a set meeting every violation, with both minima attained.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 4.3, p. 107, concerns the representability of monotone Boolean
rules by monotone terms. The exact weighted disagreement repair cost as a minimum cover of
comparable violations, together with the smallest and largest completions from the retained
observations, is proved here. -/
theorem monotone_cube_repair_cover {n : ℕ} (f : BoolCube n → Bool) (w : BoolCube n → ℝ)
    (nonneg : ∀ x, 0 ≤ w x) :
    let cover := fun A : Finset (BoolCube n) =>
      ∀ x y,x≤y → f x=true → f y=false → x∈A ∨ y∈A
    let ok := fun (A : Finset (BoolCube n)) (g : BoolCube n → Bool) =>
      Monotone g ∧ ∀ x,x∉A → g x=f x
    let lo := fun A (x : BoolCube n) => decide (∃ z,z∉A ∧ z≤x ∧ f z=true)
    let hi := fun A (x : BoolCube n) => decide (¬∃ z,z∉A ∧ x≤z ∧ f z=false)
    let cost := fun A : Finset (BoolCube n) => ∑ x∈A,w x
    let edit := fun g : BoolCube n → Bool => univ.filter fun x => f x≠g x
    (∀ A,cover A ↔ ∃ g,ok A g) ∧
      (∀ A,cover A → IsLeast {g | ok A g} (lo A) ∧ IsGreatest {g | ok A g} (hi A)) ∧
      ∃ g,Monotone g ∧ IsLeast {v : ℝ | ∃ h,Monotone h ∧ cost (edit h)=v} (cost (edit g)) ∧
        IsLeast {v : ℝ | ∃ A,cover A ∧ cost A=v} (cost (edit g)) := by
  classical
  intro cover ok lo hi cost edit
  have ordered {a b : Bool} : a≤b ↔ (a=true → b=true) := by cases a <;> cases b <;> decide
  have extend A (c : cover A) : IsLeast {g | ok A g} (lo A) ∧ IsGreatest {g | ok A g} (hi A) := by
    have agree x y (nx : x∉A) (ny : y∉A) (le : x≤y) : f x≤f y := by
      apply ordered.mpr; intro fx; cases fy : f y with
      | true => rfl
      | false => exact ((c x y le fx fy).elim nx ny).elim
    have low x : lo A x=true ↔ ∃ z,z∉A ∧ z≤x ∧ f z=true := decide_eq_true_iff
    have high x : hi A x=true ↔ ¬∃ z,z∉A ∧ x≤z ∧ f z=false := decide_eq_true_iff
    have lm : Monotone (lo A) := by
      intro x y xy; apply ordered.mpr; intro l; obtain ⟨z,nz,zx,fz⟩ := (low x).mp l
      exact (low y).mpr ⟨z,nz,zx.trans xy,fz⟩
    have hm : Monotone (hi A) := by
      intro x y xy; apply ordered.mpr; intro h; apply (high y).mpr
      rintro ⟨z,nz,yz,fz⟩; exact (high x).mp h ⟨z,nz,xy.trans yz,fz⟩
    refine ⟨⟨⟨lm,?_⟩,?_⟩,⟨⟨hm,?_⟩,?_⟩⟩
    · intro x nx; apply le_antisymm
      · apply ordered.mpr; intro l; obtain ⟨z,nz,zx,fz⟩ := (low x).mp l
        exact ordered.mp (agree _ _ nz nx zx) fz
      · exact ordered.mpr fun fx => (low x).mpr ⟨x,nx,le_rfl,fx⟩
    · rintro g ⟨mono,keep⟩ x; apply ordered.mpr; intro l; obtain ⟨z,nz,zx,fz⟩ := (low x).mp l
      exact ordered.mp (mono zx) ((keep z nz).trans fz)
    · intro x nx; apply le_antisymm
      · apply ordered.mpr; intro h; cases fx : f x with
        | true => rfl
        | false => exact ((high x).mp h ⟨x,nx,le_rfl,fx⟩).elim
      · apply ordered.mpr; intro l; apply (high x).mpr; rintro ⟨z,nz,xz,fz⟩
        exact Bool.noConfusion ((ordered.mp (agree _ _ nx nz xz) l).symm.trans fz)
    · rintro g ⟨mono,keep⟩ x; apply ordered.mpr; intro h; apply (high x).mpr
      rintro ⟨z,nz,xz,fz⟩
      exact Bool.noConfusion ((ordered.mp (mono xz) h).symm.trans ((keep z nz).trans fz))
  have test A : cover A ↔ ∃ g,ok A g := by
    refine ⟨fun h => ⟨_,(extend A h).1.1⟩,?_⟩; rintro ⟨g,mono,keep⟩ x y le fx fy
    by_contra! none; have e := ordered.mp (mono le) ((keep x none.1).trans fx)
    rw [keep y none.2,fy] at e; contradiction
  let covers := univ.filter cover
  have ne : covers.Nonempty :=
    ⟨univ,mem_filter.mpr ⟨mem_univ _,fun x _ _ _ _ => Or.inl (mem_univ x)⟩⟩
  obtain ⟨A,ha,minA⟩ := exists_min_image covers cost ne
  obtain ⟨g,mg,keep⟩ := (test A).mp (mem_filter.mp ha).2
  have realCover h (mh : Monotone h) : cover (edit h) := (test _).mpr ⟨h,mh,fun x no => by
    by_contra diff; exact no (mem_filter.mpr ⟨mem_univ _,Ne.symm diff⟩)⟩
  have le : cost (edit g)≤cost A := sum_le_sum_of_subset_of_nonneg (fun x hx => by
    by_contra no; exact (mem_filter.mp hx).2 (keep x no).symm) (fun x _ _ => nonneg x)
  have best U (cu : cover U) : cost (edit g)≤cost U :=
    le.trans (minA U (mem_filter.mpr ⟨mem_univ _,cu⟩))
  exact ⟨test,extend,g,mg,⟨⟨g,mg,rfl⟩,fun _ ⟨h,mh,e⟩ => e ▸ best _ (realCover h mh)⟩,
    ⟨⟨_,realCover g mg,rfl⟩,fun _ ⟨U,cu,e⟩ => e ▸ best U cu⟩⟩

end BooleanCube
