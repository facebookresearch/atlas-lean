/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # Word families realizing a prescribed agreement hierarchy -/

@[expose] public section
namespace PrefixNames
open Finset

/-- **A family realizes the hierarchy when the named classes are exactly its equal-prefix classes.**
Words have a common finite length. Level names are arbitrary: only their equality at
the same depth is observed. The last level need not separate the individual words.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word positions and prefixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
indexed finite words. The hierarchy observation is local. Defined here. -/
def Fits {I J A : Type*} {h : Nat} (P : Nat → I → J) (w : Fin h → I → A) :=
  ∀ k ≤ h, ∀ i j, P k i = P k j ↔ ∀ t : Fin h, t.val < k → w t i = w t j

open scoped Classical in
/-- **Word families are counted by independent injections of child classes into the alphabet.**
Start with one empty-prefix class and let each successive partition refine its parent.
Within a parent, its children must have distinct next letters; separate parents may
reuse the same letters. The product of the falling factorials counts every labeled
realization, and comparing each branching size to the alphabet size tests existence.
Only occupied parents and children are counted, including when the family is empty.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word positions and prefixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
indexed words and prefixes. The inverse counting formula is local. Proved here. -/
theorem inventory {I J A : Type*} [Fintype I] [Fintype A] [DecidableEq J] (h : Nat)
    (P : Nat → I → J) (root : ∀ i j, P 0 i = P 0 j)
    (nested : ∀ k < h, ∀ i j, P (k + 1) i = P (k + 1) j → P k i = P k j) :
    let parent := fun (t : Fin h) => univ.image (P t.val)
    let child := fun (t : Fin h) (b : parent t) =>
      (univ.filter (fun i => P t.val i=b.val)).image (P (t.val+1))
    Fintype.card {w : Fin h → I → A // Fits P w}=
      ∏ t : Fin h,∏ b : parent t,(Fintype.card A).descFactorial (child t b).card ∧
    (Nonempty {w : Fin h → I → A // Fits P w} ↔
      ∀ t (b : parent t),(child t b).card ≤ Fintype.card A) := by
  classical
  intro parent child
  let par (t : Fin h) (i : I) : parent t := ⟨P t i,mem_image_of_mem _ (mem_univ _)⟩
  let kid (t : Fin h) (i : I) : child t (par t i) :=
    ⟨P (t.val+1) i,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)⟩
  let E := (t : Fin h) → (b : parent t) → ↥(child t b) ↪ A
  let spell (e : E) (t : Fin h) (i : I) := e t (par t i) (kid t i)
  have localTest (w : Fin h → I → A) : Fits P w ↔ ∀ (t : Fin h) i j,P t i=P t j →
      (P (t.val+1) i=P (t.val+1) j ↔ w t i=w t j) := by
    constructor
    · intro fit t i j same; constructor
      · intro eq; exact (fit (t+1) (by omega) i j).1 eq t (by omega)
      · intro eq; apply (fit (t+1) (by omega) i j).2; intro k le
        by_cases pre : k.val < t.val
        · exact (fit t (by omega) i j).1 same k pre
        · have e : k=t := Fin.ext (by omega); exact e ▸ eq
    · intro test k hi i j; induction k with
      | zero => exact ⟨fun _ _ h => by omega,fun _ => root ..⟩
      | succ k ih =>
        let t : Fin h := ⟨k,by omega⟩; constructor
        · intro eq v vk; have old := nested k t.isLt i j eq
          by_cases lt : v.val < k
          · exact (ih (by omega)).1 old v lt
          · have same : v=t := Fin.ext (by change v.val=k; omega)
            exact same ▸ (test t i j old).1 eq
        · intro same; have old := (ih (by omega)).2 (fun v m => same v (by omega))
          exact (test t i j old).2 (same t (by dsimp [t]; omega))
  have entry (e : E) (t : Fin h) {b b' : parent t} (u : child t b) (v : child t b')
      (eq : b=b') (val : u.val=v.val) : e t b u=e t b' v := by
    subst b'; exact congrArg (e t b) (Subtype.ext val)
  have realize (e : E) : Fits P (spell e) := by
    apply (localTest _).2; intro t i j same
    have eq : par t i=par t j := Subtype.ext same
    let cj : child t (par t i) := ⟨P (t.val+1) j,eq ▸ (kid t j).property⟩
    have val : e t (par t i) cj=spell e t j := entry e t cj (kid t j) eq rfl
    rw [←val]; change _ ↔ e t (par t i) (kid t i)=e t (par t i) cj
    rw [(e t (par t i)).injective.eq_iff]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  have sample (t : Fin h) (b : parent t) (d : child t b) :
      ∃ i,P t i=b.val ∧ P (t.val+1) i=d.val := by
    obtain ⟨i,m,eq⟩ := mem_image.mp d.property; exact ⟨i,(mem_filter.mp m).2,eq⟩
  choose rep repP repC using sample
  have eval (e : E) (t b d) : spell e t (rep t b d)=e t b d := by
    have p : par t (rep t b d)=b := Subtype.ext (repP ..)
    exact entry e t (kid t _) d p (repC ..)
  let f (e : E) : {w : Fin h → I → A // Fits P w} := ⟨spell e,realize e⟩
  have inj : Function.Injective f := by
    intro e g eq; funext t b; apply Function.Embedding.ext; intro d
    have v := congrFun (congrFun (congrArg Subtype.val eq) t) (rep t b d)
    change spell e t (rep t b d)=spell g t (rep t b d) at v; simpa only [eval] using v
  have onto : Function.Surjective f := by
    rintro ⟨w,ok⟩; have test := (localTest _).1 ok
    let enc (t : Fin h) (b : parent t) : ↥(child t b) ↪ A :=
      ⟨fun d => w t (rep t b d),by
        intro d d' e; apply Subtype.ext; rw [←repC t b d,←repC t b d']
        exact (test t _ _ ((repP ..).trans (repP ..).symm)).2 e⟩
    refine ⟨enc,Subtype.ext ?_⟩; funext t i; change w t (rep t (par t i) (kid t i))=w t i
    exact (test t _ i (repP ..)).1 (repC ..)
  have equiv := Equiv.ofBijective f ⟨inj,onto⟩
  constructor
  · rw [←Fintype.card_congr equiv]; simp [E,Fintype.card_pi,Fintype.card_embedding_eq]
  · constructor
    · rintro ⟨w⟩ t b; let e := equiv.symm w t b
      simpa using Fintype.card_le_of_injective e e.injective
    · intro h; apply Nonempty.intro; apply f; intro t b
      exact (Fintype.equivFin _).toEmbedding.trans ((Fin.castLEEmb (by simpa using h t b)).trans
        (Fintype.equivFin A).symm.toEmbedding)

end PrefixNames
