/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Reserving trees in an acyclic parse-rule census -/

@[expose] public section
namespace RuleCensus

/-- **A schedule expands the leftmost pending root using a named rule token.**
An empty child list finishes a leaf. Binary forks supply their two child types
in order. The same rule name may be required many times, and distinct rules
may expand the same nonterminal. Empty schedules retain the remaining roots.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse rules. The stock semantics is local. Defined here. -/
inductive run {I R : Type*} (head : R → I) (kids : R → List I) : List I → List R → List I → Prop
  | idle (s) : run head kids s [] s
  | use {r t w s} (next : run head kids (kids r++t) w s) : run head kids (head r::t) (r::w) s

/-- **Type balance tests both completion and reservation of a prescribed expansion prefix.**
Assume every child has strictly lower rank than its parent. A multiset of rule
tokens fills exactly the given roots precisely when consumption by parent type
matches root supply plus all child supplies. More strongly, any legal prefix
using available tokens can be committed first: the remaining tokens still
complete the pending roots. Thus packing a specified derivation into a complete
batch does not require a new search over unrelated rule choices.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
parse trees. The acyclic census and reservation theorem is local. Proved here. -/
theorem reserve {I R : Type*} [DecidableEq I] (head : R → I) (kids : R → List I)
    (height : I → Nat) (decrease : ∀ r, ∀ x ∈ kids r, height x < height (head r)) :
    let bal := fun (s : List I) (w : List R) =>
      ∀ i,s.count i+(w.flatMap kids).count i=(w.map head).count i
    (∀ s w,bal s w ↔ ∃ v,w.Perm v ∧ run head kids s v []) ∧
      ∀ s w pref left (pending : List I),bal s w → w.Perm (pref++left) →
        run head kids s pref pending →
        ∃ suffix,left.Perm suffix ∧ run head kids pending suffix [] := by
  classical
  intro bal
  have permute s {a b : List R} (eq : a.Perm b) : bal s a ↔ bal s b := by
    dsimp [bal]
    simp only [(eq.flatMap (fun _ _ => List.Perm.refl _)).count_eq,(eq.map head).count_eq]
  have step t r w : bal (head r::t) (r::w) ↔ bal (kids r++t) w := by
    dsimp [bal]
    simp only [List.count_cons,List.flatMap_cons,List.count_append,List.map_cons]
    constructor <;> intro h i <;> have v:=h i <;> omega
  have prefixLaw {s p z} (exec : run head kids s p z) w : bal s (p++w) ↔ bal z w := by
    induction exec with | idle => rfl | use tail ih => exact (step _ _ _).trans ih
  have fill s w (ok : bal s w) : ∃ v,w.Perm v ∧ run head kids s v [] := by
    generalize len : w.length=n; induction n using Nat.strong_induction_on generalizing s w with
    | ind n ih =>
      cases s with
      | nil =>
        by_cases empty : w=[]; · subst w; exact ⟨[],.refl _,.idle _⟩
        have live : w.toFinset.Nonempty := by simpa using empty
        obtain ⟨r,rm,maximal⟩:=Finset.exists_max_image w.toFinset (fun r => height (head r)) live
        have no : head r ∉ w.flatMap kids := by
          intro mem; obtain ⟨z,zm,child⟩:=List.mem_flatMap.mp mem
          have a:=decrease z _ child; have b:=maximal z (List.mem_toFinset.mpr zm); omega
        have k:=ok (head r); simp [List.count_eq_zero.mpr no] at k
        have used : head r ∈ w.map head := List.mem_map.mpr ⟨r,List.mem_toFinset.mp rm,rfl⟩
        exact False.elim ((List.count_pos_iff.mpr used).ne' k.symm)
      | cons x t =>
        have rhs:=ok x
        have pos : 0<(w.map head).count x := by simp [List.count_cons_self] at rhs; omega
        obtain ⟨r,inW,eq⟩:=List.mem_map.mp (List.count_pos_iff.mp pos); subst x
        have swap:=List.perm_cons_erase inW; have next := (step _ _ _).1 ((permute _ swap).1 ok)
        obtain ⟨v,pm,tail⟩:=ih (w.erase r).length (by have e:=swap.length_eq; simp at e; omega)
          _ _ next rfl
        exact ⟨r::v,swap.trans (pm.cons _),.use tail⟩
  constructor
  · intro s w; refine ⟨fill _ _,?_⟩; rintro ⟨v,pm,exec⟩; apply (permute _ pm).2
    have h:=(prefixLaw exec []).2 (by simp [bal]); simpa using h
  · intro s w p rest z ok pm exec; exact fill _ _ ((prefixLaw exec rest).1 ((permute _ pm).1 ok))

/-- **A chosen full derivation can be packed up to its tightest rule quota.**
Start with a realizable census for identical roots. To force the first $k$ roots
to use one specified complete rule trace, it suffices and is necessary that the
batch has those roots and enough copies of each named rule in the trace. The
remaining census is realized by actual leftmost expansions, not just a residual
vector satisfying inequalities.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies full parse trees. The integral packing criterion is local. Proved here. -/
theorem copies {I R : Type*} [DecidableEq R] (head : R → I) (kids : R → List I)
    (height : I → Nat) (dec : ∀ r, ∀ x ∈ kids r, height x < height (head r)) (root : I)
    (M k : Nat) (room : k ≤ M) (w pat : List R) (tree : run head kids [root] pat [])
    (full : ∃ v, w.Perm v ∧ run head kids (List.replicate M root) v []) :
    (∀ r,k*pat.count r≤w.count r) ↔ ∃ tail,w.Perm ((List.replicate k pat).flatten++tail) ∧
      run head kids (List.replicate (M-k) root) tail [] := by
  classical
  have keep {u p v} (ok : run head kids u p v) s : run head kids (u++s) p (v++s) := by
    induction ok with
    | idle => exact .idle _
    | use _ ih => exact .use (by simpa [List.append_assoc] using ih)
  have join {u p v} (ok : run head kids u p v) {q s} (next : run head kids v q s) :
      run head kids u (p++q) s := by
    induction ok with | idle => exact next | use _ ih => exact .use (ih next)
  have repeated j t :
      run head kids (List.replicate j root++t) (List.replicate j pat).flatten t := by
    induction j with
    | zero => exact .idle _
    | succ j ih => simp only [List.replicate_succ,List.flatten_cons,List.cons_append]
                   exact join (keep tree _) ih
  have stock := (repeated k (List.replicate (M-k) root))
  rw [←List.replicate_add,Nat.add_sub_of_le room] at stock
  have ct j r : (List.replicate j pat).flatten.count r=j*pat.count r := by
    induction j with
    | zero => simp
    | succ j ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]
  have theorem' := reserve head kids height dec; have bal := (theorem'.1 _ _).2 full
  constructor
  · intro cap; have sub : (List.replicate k pat).flatten.Subperm w :=
      List.subperm_iff_count.mpr (by simpa only [ct] using cap)
    obtain ⟨v,pv,subv⟩:=List.subperm_iff.mp sub; obtain ⟨rem,eq⟩:=subv.exists_perm_append
    have split:=pv.symm.trans eq; obtain ⟨tail,pt,done⟩:=theorem'.2 _ _ _ _ _ bal split stock
    exact ⟨tail,split.trans (pt.append_left _),done⟩
  · rintro ⟨tail,perm,_⟩ r; have h:=perm.count_eq r; rw [List.count_append,ct] at h; omega

end RuleCensus
