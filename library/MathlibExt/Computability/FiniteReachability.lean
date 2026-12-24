/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RE
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Computability.Primrec.List
import MathlibExt.Computability.RE

/-!
# Reachability in a computable graph with finite reachable sets

Consider a directed graph in which a primitive recursive function lists the finitely many successors
of each vertex. If only finitely many vertices can be reached from each vertex, then a computable
function decides whether one vertex can be reached from another one. No computable bound on the
number of reachable vertices is needed.

## Main result

* `MetaMathlibExt.ComputablePred.reflTransGen`: reachability in such a graph is a computable
  predicate on pairs of vertices.
-/

public section

namespace MetaMathlibExt

open Relation

/-- **Reachability with finite reachable sets is decidable.** Let `α` be a type with a primitive
recursive encoding into `ℕ`, and let `next` be a primitive recursive function that sends each
`a : α` to a finite list of elements of `α`. An element `b` can be reached from `a` when finitely
many steps, possibly none, lead from `a` to `b`, where a step leads from `x` to an element of
`next x`. If for every `a` only finitely many elements can be reached from `a`, then the predicate
on pairs `(a, b)` that `b` can be reached from `a` is computable.

The proof shows that both the predicate and its negation are recursively enumerable. If `b` can be
reached from `a`, then `b` appears after finitely many replacements of a list, at first `[a]`, by
the list of the successors of its elements. If not, then the finite list of the elements that can be
reached from `a` certifies this: it contains `a` and the successors of its elements but not `b`. -/
theorem ComputablePred.reflTransGen {α : Type*} [Primcodable α] {next : α → List α}
    (hnext : Primrec next) (hfin : ∀ a, {b | ReflTransGen (fun x y => y ∈ next x) a b}.Finite) :
    ComputablePred fun p : α × α => ReflTransGen (fun x y => y ∈ next x) p.1 p.2 := by
  classical
  have hmem : PrimrecRel fun (b : α) (l : List α) => b ∈ l :=
    ((Primrec.eq (α := α)).exists_mem_list.comp Primrec.snd Primrec.fst).of_eq fun p => by simp
  refine _root_.ComputablePred.computable_iff_re_compl_re'.2 ⟨?_, ?_⟩
  · let step (l : List α) : List α := l.flatMap next
    have hstep (a b : α) :
        (∃ n, b ∈ step^[n] [a]) ↔ ReflTransGen (fun x y => y ∈ next x) a b := by
      constructor
      · rintro ⟨n, hb⟩
        induction n generalizing b with
        | zero => exact List.mem_singleton.1 hb ▸ .refl
        | succ n ih =>
          rw [Function.iterate_succ_apply'] at hb
          obtain ⟨c, hc, hb⟩ := List.mem_flatMap.1 hb
          exact (ih c hc).tail hb
      · intro h
        induction h with
        | refl => exact ⟨0, List.mem_singleton_self a⟩
        | tail _ h ih =>
          obtain ⟨n, hn⟩ := ih
          refine ⟨n + 1, ?_⟩
          rw [Function.iterate_succ_apply']
          exact List.mem_flatMap.2 ⟨_, hn, h⟩
    have hR : PrimrecPred fun q : (α × α) × ℕ => q.1.2 ∈ step^[q.2] [q.1.1] :=
      hmem.comp (Primrec.snd.comp Primrec.fst) (Primrec.nat_iterate Primrec.snd
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) (Primrec.const []))
        (Primrec.list_flatMap Primrec.snd (hnext.comp Primrec.snd)))
    exact (REPred.exists (R := fun (p : α × α) (n : ℕ) => p.2 ∈ step^[n] [p.1])
      hR.computablePred.to_re).of_eq fun p => hstep p.1 p.2
  · have hclosed : PrimrecRel fun k l : List α => ∀ x ∈ k, ∀ y ∈ next x, y ∈ l :=
      PrimrecRel.forall_mem_list (R := fun (x : α) (l : List α) => ∀ y ∈ next x, y ∈ l)
        (hmem.forall_mem_list.comp (hnext.comp Primrec.fst) Primrec.snd)
    have hR : PrimrecPred fun q : (α × α) × List α =>
        q.1.1 ∈ q.2 ∧ (∀ x ∈ q.2, ∀ y ∈ next x, y ∈ q.2) ∧ ¬ q.1.2 ∈ q.2 :=
      (hmem.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).and
        ((hclosed.comp Primrec.snd Primrec.snd).and
          (hmem.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).not)
    refine (REPred.exists (R := fun (p : α × α) (l : List α) =>
      p.1 ∈ l ∧ (∀ x ∈ l, ∀ y ∈ next x, y ∈ l) ∧ ¬ p.2 ∈ l) hR.computablePred.to_re).of_eq
      fun ⟨a, b⟩ => ⟨?_, fun h => ?_⟩
    · rintro ⟨l, ha, hl, hb⟩ h
      have key : ∀ c, ReflTransGen (fun x y => y ∈ next x) a c → c ∈ l := fun c hc => by
        induction hc with
        | refl => exact ha
        | tail _ h ih => exact hl _ ih _ h
      exact hb (key b h)
    · have hl (c : α) :
          c ∈ (hfin a).toFinset.toList ↔ ReflTransGen (fun x y => y ∈ next x) a c := by simp
      exact ⟨(hfin a).toFinset.toList, (hl a).2 .refl,
        fun x hx y hy => (hl y).2 (((hl x).1 hx).tail hy), fun hb => h ((hl b).1 hb)⟩

end MetaMathlibExt
