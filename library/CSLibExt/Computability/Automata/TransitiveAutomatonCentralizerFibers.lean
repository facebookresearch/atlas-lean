/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # State symmetries of a transitive deterministic letter action -/

@[expose] public section
namespace LetterSym
open Finset

/-- **A commuting map can be applied either before or after reading each letter.**
The letter names are fixed; no initial or accepting state is required to be preserved.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
deterministic transitions. This symmetry condition is local. Defined here. -/
def Commutes {Q A : Type*} (d : Q → A → Q) (f : Q → Q) := ∀ x a,f (d x a)=d (f x) a

open scoped Classical in
/-- **A root image passes finite edge tests precisely when it extends to a unique symmetry.**
Choose the empty access word for the root. Read the chosen access word for each state
starting at the candidate image and test every transition against these readings.
Strong connectivity makes every extension
surjective and hence invertible on the finite state space. Evaluation is free at
every state, so the common orbit size divides the state count. Input letters need
not act by permutations.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
finite-state runs. The extension, orbit census and divisibility are local. Proved here. -/
theorem fibers {Q A : Type*} [Fintype Q] [Fintype A] (d : Q → A → Q) (o : Q)
    (path : Q → List A) (start : path o = []) (access : ∀ x, (path x).foldl d o = x)
    (transitive : ∀ x y, ∃ w : List A, w.foldl d x = y) :
    let G := (univ : Finset (Q → Q)).filter (Commutes d)
    let extend := fun z x => (path x).foldl d z
    let usable := univ.filter (fun z => ∀ x a,extend z (d x a)=d (extend z x) a)
    (∀ z,z ∈ usable ↔ ∃! f : Q → Q,f ∈ G ∧ f o=z) ∧ G.card=usable.card ∧
      (∀ f ∈ G,Function.Bijective f) ∧ (∀ x,(G.image (fun f => f x)).card=G.card) ∧
      G.card ∣ Fintype.card Q := by
  classical
  intro G extend usable
  have word {f} (h : Commutes d f) w x : f (List.foldl d x w)=w.foldl d (f x) := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih => exact (ih _).trans (congrArg (fun z => w.foldl d z) (h x a))
  have comm {f} (h : f ∈ G) := (mem_filter.mp h).2
  have ext {f g} (hf : f ∈ G) (hg : g ∈ G) x (e : f x=g x) : f=g := by
    funext y; obtain ⟨w,rfl⟩ := transitive x y; rw [word (comm hf),word (comm hg),e]
  have shape {f} (fm : f ∈ G) : extend (f o)=f := by
    funext x; dsimp only [extend]; rw [←word (comm fm),access]
  have accept {z} (m : z ∈ usable) : extend z ∈ G := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
  have seed {f} (m : f ∈ G) : f o ∈ usable := by
    apply mem_filter.mpr; exact ⟨mem_univ _,by rw [shape m]; exact comm m⟩
  have root z : extend z o=z := by simp [extend,start]
  have img x : (G.image (fun f => f x)).card=G.card :=
    card_image_of_injOn (fun _ fm _ gm e => ext fm gm x e)
  have surj {f} (fm : f ∈ G) : Function.Surjective f := by
    intro y; obtain ⟨w,eq⟩ := transitive (f o) y; exact ⟨w.foldl d o,(word (comm fm) _ _).trans eq⟩
  have idm : id ∈ G := mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩
  let S : Setoid Q := ⟨fun x y => ∃ f ∈ G,f x=y,⟨fun x => ⟨id,idm,rfl⟩,by
    rintro x _ ⟨f,fm,rfl⟩
    let E := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr (surj fm),surj fm⟩
    refine ⟨E.symm,mem_filter.mpr ⟨mem_univ _,?_⟩,E.symm_apply_apply x⟩
    intro y a; apply E.injective; rw [E.apply_symm_apply]; change _=f (d (E.symm y) a)
    rw [comm fm]; exact congrArg (fun z => d z a) (E.apply_symm_apply y).symm,by
    rintro x _ z ⟨f,fm,rfl⟩ ⟨g,gm,e⟩
    exact ⟨g ∘ f,mem_filter.mpr ⟨mem_univ _,fun u a =>
      (congrArg g (comm fm u a)).trans (comm gm _ _)⟩,e⟩⟩⟩
  have part (y : Quotient S) :
      (univ.filter (fun x => Quotient.mk S x=y))=G.image (fun f => f y.out) := by
    ext x; simp only [mem_filter,mem_univ,true_and,mem_image]; constructor
    · intro eq; exact Quotient.exact ((Quotient.out_eq y).trans eq.symm)
    · intro h; exact (Quotient.sound (s:=S) h).symm.trans (Quotient.out_eq y)
  have count := card_eq_sum_card_fiberwise (s:=(univ : Finset Q)) (t:=(univ : Finset (Quotient S)))
    (f:=Quotient.mk S) (fun _ _ => mem_univ _)
  have eq : usable=G.image (fun f => f o) := by
    ext z; rw [mem_image]; exact ⟨fun m => ⟨extend z,accept m,root _⟩,fun ⟨f,m,e⟩ => e ▸ seed m⟩
  refine ⟨fun z => ⟨fun m => ⟨extend z,⟨accept m,root _⟩,
    fun f h => ext h.1 (accept m) o (h.2.trans (root _).symm)⟩,
    fun ⟨f,h,_⟩ => h.2 ▸ seed h.1⟩,by rw [eq,img],
    fun f fm => ⟨Finite.injective_iff_surjective.mpr (surj fm),surj fm⟩,img,?_⟩
  simp only [part,img,sum_const,nsmul_eq_mul,card_univ] at count
  exact ⟨_,count.trans (Nat.mul_comm ..)⟩

end LetterSym
