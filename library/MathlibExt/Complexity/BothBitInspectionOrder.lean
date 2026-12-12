/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Permutation
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

private def reads (f : ℝ → ℝ) (L : List ℝ) : ℝ := L.foldr (fun x r => 1+f x*r) 0

private lemma exchange (f : ℝ → ℝ) (A B : List ℝ) (x y : ℝ) :
    reads f (A++x::y::B)-reads f (A++y::x::B)=(A.map f).prod*(f x-f y) := by
  induction A with
  | nil => simp [reads]; ring
  | cons z A ih =>
    change (1+f z*reads f (A++x::y::B))-(1+f z*reads f (A++y::x::B))=_
    rw [List.map_cons,List.prod_cons]; linarith only [congrArg (f z*·) ih]

private lemma adjacent (L : List ℝ) : (∀ x∈L,∀ y∈L,x=y) ∨
    ∃ A x y B,L=A++x::y::B ∧ x≠y := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rcases ih with all|⟨A,u,v,B,rfl,uv⟩
    · cases L with
      | nil => simp
      | cons y L =>
        by_cases e : x=y
        · subst x; left; intro i hi j hj; exact all i (by simpa using hi) j (by simpa using hj)
        · exact Or.inr ⟨[],x,y,L,rfl,e⟩
    · exact Or.inr ⟨x::A,u,v,B,rfl,uv⟩

/-- **When observing the first bit cannot improve a fixed order for finding both values.**
All bits, including the first, are mutually independent. The first bit and every bit of the
remaining finite list have success probabilities strictly between zero and one. Stop when both
values have been seen or the list is exhausted, at unit cost per inspection. A single fixed
tail order minimizes expected further cost among all pairs of orders chosen by first
outcome exactly when every remaining bias is the same. For an adjacent exchange the
branch cost change is the prefix survival probability times the difference of the two
survival probabilities; the two branches have opposite preferences at unequal biases.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, asks about independent bits at unequal interior
biases. The two-branch inspection criterion and its exact exchange gain are proved here. -/
theorem both_bit_inspection_order (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (L : List ℝ)
    (interior : ∀ x ∈ L, x ∈ Set.Ioo (0 : ℝ) 1) :
    let C := fun (f : ℝ → ℝ) (s : List ℝ) => s.foldr (fun x t => 1+f x*t) 0
    let cost := fun u v => r*C id u+(1-r)*C (fun x => 1-x) v
    (∀ (A B : List ℝ) x y (f : ℝ → ℝ),C f (A++x::y::B)-C f (A++y::x::B)=
        (A.map f).prod*(f x-f y)) ∧
      ((∃ s,L.Perm s ∧ ∀ u v,L.Perm u → L.Perm v → cost s s≤cost u v) ↔ ∀ x∈L,∀ y∈L,x=y) := by
  intro C cost
  refine ⟨fun A B x y f => exchange ..,⟨?_,?_⟩⟩
  · rintro ⟨s,perm,best⟩; rcases adjacent s with all|⟨A,x,y,B,e,ne⟩
    · exact fun x hx y hy => all x (perm.mem_iff.mp hx) y (perm.mem_iff.mp hy)
    · subst s; let t := A++y::x::B
      have perm' : L.Perm t := perm.trans ((List.Perm.swap y x B).append_left A)
      have surv (f : ℝ → ℝ) (hf : ∀ z∈L,0<f z) : 0<(A.map f).prod := by
        apply List.prod_pos; intro z hz; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
        exact hf u (perm.mem_iff.mpr (List.mem_append_left _ hu))
      exfalso; rcases lt_or_gt_of_ne ne with lt|gt
      · have z := exchange (fun x => 1-x) A B x y
        have pref := surv (fun x => 1-x) (fun u hu => sub_pos.mpr (interior u hu).2)
        have strict := mul_pos pref (show 0<(1-x)-(1-y) by linarith only [lt])
        rw [←z] at strict; have opt := best _ t perm perm'
        change r*reads id _+(1-r)*reads _ _≤r*reads id _+(1-r)*reads _ t at opt
        dsimp only [t] at opt; linarith only [opt,mul_pos (sub_pos.mpr hr.2) strict]
      · have z := exchange id A B x y; simp only [id_eq] at z
        have strict := mul_pos (surv id (fun u hu => (interior u hu).1)) (sub_pos.mpr gt)
        rw [←z] at strict; have opt := best t _ perm' perm
        change r*reads id _+(1-r)*reads _ _≤r*reads id t+(1-r)*reads _ _ at opt
        dsimp only [t] at opt; linarith only [opt,mul_pos hr.1 strict]
  · intro all; refine ⟨L,List.Perm.refl _,?_⟩
    have eq (u : List ℝ) (hu : L.Perm u) : u=L := by
      cases L with
      | nil => simpa using hu.symm
      | cons a L =>
        have aa : a∈a::L := by simp
        have e := List.eq_replicate_of_mem (fun x (hx : x∈u) => all _ (hu.mem_iff.mpr hx) _ aa)
        have e' := List.eq_replicate_of_mem (fun x (hx : x∈a::L) => all _ hx _ (by simp : a∈a::L))
        exact e.trans ((congrArg (fun n => List.replicate n a) hu.length_eq.symm).trans e'.symm)
    intro u v hu hv; rw [eq u hu,eq v hv]

end MathlibExt.Probability
