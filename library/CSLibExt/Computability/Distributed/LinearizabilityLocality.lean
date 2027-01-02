/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.Linearizability
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Sort
import Mathlib.Order.Extension.Linear

/-!
# Herlihy-Wing locality, composition direction

The converse of the projection direction proved in
`CSLibExt.Computability.Distributed.Linearizability`: a well-formed history
whose projection onto every object is linearizable is itself linearizable.
Together the two directions characterize linearizability of a history by
linearizability of its per-object projections. The characterization assumes the empty trace is
legal for every object (`spec o []`), which the projection direction needs (projecting to
another object can yield the empty history); the composition direction
(`linearizable_of_forall_proj`) does not require it.

## Main results

* `rtBefore`: real-time precedence between two completed operations.
* `linearizable_of_forall_proj`: Herlihy-Wing locality, composition direction.
* `linearizable_iff_forall_proj`: a well-formed history is linearizable if and only if every
  per-object projection is, provided the empty trace is legal for every object.

## References

* M. P. Herlihy and J. M. Wing, *Linearizability: a correctness condition for
  concurrent objects*, ACM Transactions on Programming Languages and Systems
  12(3) (1990), 463–492.
-/

@[expose] public section

namespace Cslib.Distributed.Linearizability

/-- Real-time precedence: a responds before b is invoked. -/
def rtBefore (a b : OpRec) : Prop := a.hi < b.lo

/-- Order given by the per-object lists `L`: `a` and `b` are on the same object, and the first
position of `a` in the list of that object is smaller than that of `b` (an operation missing from
the list counts as after its end). -/
private def ObjBefore (L : ℕ → List OpRec) (a b : OpRec) : Prop :=
  a.obj = b.obj ∧ (L a.obj).idxOf a < (L a.obj).idxOf b

/-- Precedence between two operations `a` and `b` of `H`: `a` responds before `b` is invoked, or
`a` comes before `b` in the list of their common object. -/
private def Prec (H : List OpRec) (L : ℕ → List OpRec) (a b : OpRec) : Prop :=
  a ∈ H ∧ b ∈ H ∧ (rtBefore a b ∨ ObjBefore L a b)

private theorem ObjBefore.trans {L : ℕ → List OpRec} {a b c : OpRec} (h : ObjBefore L a b)
    (h' : ObjBefore L b c) : ObjBefore L a c :=
  ⟨h.1.trans h'.1, h.2.trans (h.1 ▸ h'.2)⟩

/-- Suppose every list `L o` respects the real-time order and every operation of `H` is in the list
of its object. If `a` and `b` are in `H`, and `a` equals `b` or comes before it in the list of
their common object, then `a` is invoked no later than `b` responds. -/
private theorem lo_le_hi {H : List OpRec} {L : ℕ → List OpRec} (hRT : ∀ o, RespectsRT (L o))
    (hmem : ∀ x ∈ H, x ∈ L x.obj) {a b : OpRec} (ha : a ∈ H) (hb : b ∈ H)
    (h : a = b ∨ ObjBefore L a b) : a.lo ≤ b.hi := by
  obtain rfl | ⟨ho, h⟩ := h
  · exact a.lo_lt_hi.le
  · have hb' : b ∈ L a.obj := ho ▸ hmem b hb
    have := List.pairwise_iff_getElem.1 (hRT a.obj) _ _ (List.idxOf_lt_length_of_mem (hmem a ha))
      (List.idxOf_lt_length_of_mem hb') h
    simpa using this

/-- Suppose every list `L o` respects the real-time order and every operation of `H` is in the list
of its object. If a precedence path leads from `x` to `y`, then `x` comes before `y` in the list of
their common object, or some `u` in `H` responds before some `v` in `H` is invoked, where `x`
equals `u` or comes before it in the list of their common object, and `v` equals `y` or comes
before it in the list of their common object. -/
private theorem path_cases {H : List OpRec} {L : ℕ → List OpRec} (hRT : ∀ o, RespectsRT (L o))
    (hmem : ∀ x ∈ H, x ∈ L x.obj) {x y : OpRec} (h : Relation.TransGen (Prec H L) x y) :
    ObjBefore L x y ∨ ∃ u ∈ H, ∃ v ∈ H, (x = u ∨ ObjBefore L x u) ∧ u.hi < v.lo ∧
      (v = y ∨ ObjBefore L v y) := by
  induction h with
  | single h =>
      obtain ⟨hx, hy, h | h⟩ := h
      · exact .inr ⟨_, hx, _, hy, .inl rfl, h, .inl rfl⟩
      · exact .inl h
  | @tail m z _ h ih =>
      obtain ⟨hm, hz, h⟩ := h
      obtain ih | ⟨u, hu, v, hv, hxu, huv, hvm⟩ := ih
      · obtain h | h := h
        · exact .inr ⟨m, hm, z, hz, .inr ih, h, .inl rfl⟩
        · exact .inl (ih.trans h)
      · obtain h | h := h
        · have := lo_le_hi hRT hmem hv hm hvm
          exact .inr ⟨u, hu, z, hz, hxu, by unfold rtBefore at h; omega, .inl rfl⟩
        · refine .inr ⟨u, hu, v, hv, hxu, huv, .inr ?_⟩
          obtain rfl | hvm := hvm
          exacts [h, hvm.trans h]

/-- Precedence is acyclic, that is, no precedence path leads from an operation back to itself,
provided every list `L o` respects the real-time order and every operation of `H` is in the list of
its object. -/
private theorem prec_acyclic {H : List OpRec} {L : ℕ → List OpRec} (hRT : ∀ o, RespectsRT (L o))
    (hmem : ∀ x ∈ H, x ∈ L x.obj) (a : OpRec) : ¬ Relation.TransGen (Prec H L) a a := by
  intro h
  obtain h | ⟨u, hu, v, hv, hau, huv, hva⟩ := path_cases hRT hmem h
  · exact lt_irrefl _ h.2
  · refine absurd (lo_le_hi hRT hmem hv hu ?_) (not_le.2 huv)
    obtain rfl | hva := hva
    · exact hau
    · obtain rfl | hau := hau
      exacts [.inr hva, .inr (hva.trans hau)]

/-- Herlihy-Wing locality, composition direction: a well-formed
history whose projection onto every object is linearizable is
linearizable. -/
theorem linearizable_of_forall_proj (spec : SeqSpec) (H : List OpRec)
    (hwf : WellFormed H) (h : ∀ o, Linearizable spec (proj H o)) :
    Linearizable spec H := by
  classical
  choose L hperm hRT hleg using fun o => (h o).2
  have hmemL {o x} : x ∈ L o ↔ x ∈ H ∧ x.obj = o := by simp [(hperm o).mem_iff, proj]
  have hmem : ∀ x ∈ H, x ∈ L x.obj := fun x hx => hmemL.2 ⟨hx, rfl⟩
  have hacyc := prec_acyclic hRT hmem
  have hnodup : H.Nodup := (List.nodup_flatMap.1 hwf).2.imp fun h heq => by simp [heq] at h
  -- Extend the precedence to a linear order and sort the history by it.
  have : IsPartialOrder OpRec (Relation.ReflTransGen (Prec H L)) :=
    { refl := fun _ => .refl
      trans := fun _ _ _ => .trans
      antisymm := fun a b hab hba => by
        obtain rfl | hab := Relation.reflTransGen_iff_eq_or_transGen.1 hab
        · rfl
        · exact absurd (hab.trans_left hba) (hacyc a) }
  obtain ⟨s, hs, hle⟩ := extend_partialOrder (Relation.ReflTransGen (Prec H L))
  have hPs {a b} (hab : Prec H L a b) : s a b := hle _ _ (.single hab)
  have hlin := List.pairwise_insertionSort s H
  have hlinH := List.perm_insertionSort s H
  refine ⟨hwf, H.insertionSort s, hlinH, ?_, fun o => ?_⟩
  · refine hlin.imp_of_mem fun {a b} ha hb hab hba => ?_
    have hP : Prec H L b a := ⟨hlinH.mem_iff.1 hb, hlinH.mem_iff.1 ha, .inl hba⟩
    obtain rfl := antisymm_of s hab (hPs hP)
    exact hacyc a (.single hP)
  · have hLo : (L o).Pairwise s := by
      have hn : (L o).Nodup := (hperm o).nodup_iff.2 (hnodup.filter _)
      refine List.pairwise_iff_getElem.2 fun i j hi hj hij => hPs ?_
      obtain ⟨h1, h1'⟩ := hmemL.1 (List.getElem_mem hi)
      obtain ⟨h2, h2'⟩ := hmemL.1 (List.getElem_mem hj)
      refine ⟨h1, h2, .inr ⟨h1'.trans h2'.symm, ?_⟩⟩
      rwa [h1', hn.idxOf_getElem, hn.idxOf_getElem]
    have hfilter : (H.insertionSort s).filter (fun r => r.obj = o) = L o :=
      ((hlinH.filter _).trans (hperm o).symm).eq_of_pairwise' (hlin.filter _) hLo
    have hself : (L o).filter (fun r => r.obj = o) = L o :=
      List.filter_eq_self.2 fun x hx => by simpa using (hmemL.1 hx).2
    rw [hfilter, ← hself]
    exact hleg o o

/-- Herlihy-Wing locality, both directions: a well-formed history
is linearizable if and only if its projection onto every object
is linearizable, provided the empty sequence is legal for every
object. -/
theorem linearizable_iff_forall_proj (spec : SeqSpec)
    (hspec : ∀ o, spec o []) (H : List OpRec) (hwf : WellFormed H) :
    Linearizable spec H ↔ ∀ o, Linearizable spec (proj H o) := by
  constructor
  · intro h o
    exact linearizable_project spec hspec H o h
  · intro h
    exact linearizable_of_forall_proj spec H hwf h

end Cslib.Distributed.Linearizability
