/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.Transposition.MarkedModel
public import CSLibExt.Bioinformatics.Rearrangement.Transposition.Budget
import Mathlib.Tactic.Linarith

/-!
# Lifting the three checked cuts

A checked three-cut plan on invariant marks lifts to three legal transpositions of the framed
permutation, gaining the same four odd cycles. This applies in particular to two or three disjoint
backward triples covering all three gaps of the distinguished triple.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph

open Equiv Equiv.Perm MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

private def cutAction (a b c v : ℕ) : ℕ :=
  if v = a then c else if v = b then a else if v = c then b else v

private def nextMarked (s : MarkedEdges.State) (a b c : ℕ) : MarkedEdges.State :=
  ⟨transposition s.order (s.order.idxOf a) (s.order.idxOf b) (s.order.idxOf c),
    (List.range s.succ.length).map fun v => s.succ.getD (cutAction a b c v) 0⟩

private theorem fin_action {m : ℕ} (a b c u : Fin m) (hac : a ≠ c) :
    ((swap b c * swap a b) u).val = cutAction a b c u := by
  simp only [Perm.mul_apply, cutAction, swap_apply_def, Fin.ext_iff] at *
  split_ifs <;> omega

private theorem swap_embedding {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ↪ β)
    (a b u : α) :
    swap (e a) (e b) (e u) = e (swap a b u) := by
  simp only [swap_apply_def, e.injective.eq_iff]
  split_ifs <;> rfl

private theorem MarkModel.of_applyCut {n m : ℕ} {p : List ℕ} {h : Framed n p}
    {s t : MarkedEdges.State}
    (M : MarkModel h m s) {o : MarkedEdges.Cut} (ho : MarkedEdges.applyCut s o = some t) :
    ∃ a b c : Fin m, s.order.idxOf a.val < s.order.idxOf b.val ∧
        s.order.idxOf b.val < s.order.idxOf c.val ∧
      t = nextMarked s a b c := by
  obtain ⟨a, b, c⟩ := o
  unfold MarkedEdges.applyCut at ho
  dsimp only at ho
  split at ho
  next hh =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨⟨hab, hbc⟩, hc⟩ := hh
    have bounded {x : ℕ} (hx : s.order.idxOf x < s.order.length) : x < m :=
      List.mem_range.1 (M.order_perm.mem_iff.1 (List.idxOf_lt_length_iff.1 hx))
    exact ⟨⟨a, bounded (by omega)⟩, ⟨b, bounded (by omega)⟩, ⟨c, bounded hc⟩, hab, hbc,
        (Option.some.inj ho).symm⟩
  next => contradiction

private theorem MarkModel.mark_mem {n m : ℕ} {p : List ℕ} {h : Framed n p} {s : MarkedEdges.State}
    (M : MarkModel h m s) (u : Fin m) : u.val ∈ s.order :=
      M.order_perm.mem_iff.2 (List.mem_range.2 u.isLt)

private theorem MarkModel.make_next {n m : ℕ} {p : List ℕ} {h : Framed n p} {s : MarkedEdges.State}
    (M : MarkModel h m s) (a b c : Fin m) (hab : s.order.idxOf a.val < s.order.idxOf b.val)
    (hbc : s.order.idxOf b.val < s.order.idxOf c.val) :
    let i := M.e a; let j := M.e b; let k := M.e c
    let q := transposition p i j k
    ∃ (hq : Framed n q) (_ : MarkModel hq m (nextMarked s a b c)),
      (oddCycles n q : ℚ) + MarkedEdges.countOdd s = oddCycles n p + MarkedEdges.countOdd
          (nextMarked s a b c) := by
  have orderAt (u v : Fin m) := M.ord (u := u) (v := v)
  let i := M.e a
  let j := M.e b
  let k := M.e c
  have hij : i.val < j.val := (orderAt a b).2 hab
  have hjk : j.val < k.val := (orderAt b c).2 hbc
  have hk : k.val ≤ n + 1 := Nat.le_of_lt_succ k.isLt
  have hq := h.after (M.pos a) hij hjk hk
  let S := (shiftPerm n i j k hij hjk hk)⁻¹
  let E := M.e.trans S.toEmbedding
  let T := swap j k * swap i j
  let t := swap b c * swap a b
  let τ := h.cyc * T
  let σ := M.perm * t
  have ea (u : Fin m) : τ (M.e u) = M.e (σ u) := by
    simp only [τ, σ, t, T, i, j, k, Perm.mul_apply, swap_embedding, M.act]
  have enext (u : Fin m) : hq.cyc (E u) = E (σ u) :=
    (h.cyc_at_old i j k (M.pos a) hij hjk hq (M.e u)).trans (congrArg S (ea u))
  have hne₃ : a ≠ c := fun eq => (hij.trans hjk).ne (congrArg (fun v => (M.e v).val) eq)
  have pos (u : Fin m) : 0 < (E u).val := by
    change 0 < shiftPosInv i j k (M.e u).val
    have hu := M.pos u
    have ha := M.pos a
    change 0 < i.val at ha
    unfold shiftPosInv; split_ifs <;> omega
  have nodup := M.order_perm.nodup_iff.2 List.nodup_range
  have lim := (List.idxOf_lt_length_iff.2 (M.mark_mem c)).le
  let next := nextMarked s a b c
  have neword (u v : Fin m) : (E u).val < (E v).val ↔
      next.order.idxOf u.val < next.order.idxOf v.val := by
    change shiftPosInv i j k (M.e u).val < shiftPosInv i j k (M.e v).val ↔ _
    simp only [next, nextMarked, idxOf_after_cut nodup hab hbc lim (M.mark_mem _)]
    exact shift_order_transport hab hbc hij hjk (orderAt u a) (orderAt u b) (orderAt u c)
      (orderAt v a) (orderAt v b) (orderAt v c) (orderAt u v)
  have newlen : next.succ.length = m := by simp [next, nextMarked, M.len]
  have newval (v : Fin m) : next.succ.getD v.val 0 = (σ v).val := by
    have lim' : v.val < next.succ.length := by rw [newlen]; exact v.isLt
    rw [List.getD_eq_getElem _ _ lim']
    simp only [next, nextMarked, List.getElem_map, List.getElem_range]
    rw [← fin_action a b c v hne₃, M.succ_eq]
    rfl
  let M' : MarkModel hq m next :=
    ⟨E, σ, (perm_transposition hab.le hbc.le).trans M.order_perm, newlen, newval, enext, pos,
        fun {u v} => neword u v⟩
  refine ⟨hq, M', ?_⟩
  have hm := oddMass_local_change M.e M.act ea (by
    intro v hv
    have off (u : Fin m) : v ≠ M.e u :=
      fun eq => hv (Finset.mem_map.2 ⟨u, Finset.mem_univ _, eq.symm⟩)
    simp only [τ, T, i, j, k, Perm.mul_apply, swap_apply_of_ne_of_ne (off _) (off _)])
  have hmass := hq.oddCycles_add_one
  rw [h.cyc_transposition hq (M.pos a) hij hjk hk, oddMass_conj] at hmass
  change _ = oddMass (SameCycle.setoid τ) at hmass
  rw [← h.oddCycles_add_one, ← M.count_eq, ← M'.count_eq, ← hmass] at hm
  linarith

open MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

private lemma MarkModel.step {n m : ℕ} {p : List ℕ} {h : Framed n p} {s t : MarkedEdges.State}
    (M : MarkModel h m s) {o : MarkedEdges.Cut} (good : MarkedEdges.applyCut s o = some t) :
    ∃ u : Cut, Legal n u ∧ ∃ (h' : Framed n (transposition p u.1 u.2.1 u.2.2)) (_ :
        MarkModel h' m t),
      oddCycles n (transposition p u.1 u.2.1 u.2.2) + MarkedEdges.countOdd s =
          oddCycles n p + MarkedEdges.countOdd t := by
  have orderAt (u v : Fin m) := M.ord (u := u) (v := v)
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := M.of_applyCut good
  obtain ⟨hq, M', hm⟩ := M.make_next a b c hab hbc
  refine ⟨((M.e a).val, (M.e b).val, (M.e c).val),
    ⟨M.pos a, (orderAt a b).2 hab, (orderAt b c).2 hbc,
      Nat.le_of_lt_succ (M.e c).isLt⟩, hq, M', ?_⟩
  exact_mod_cast hm

private theorem unpack_checked {s : MarkedEdges.State} {a b c : MarkedEdges.Cut}
    (ok : MarkedEdges.checkState s a b c = true) :
    ∃ u v t, MarkedEdges.applyCut s a = some u ∧ MarkedEdges.applyCut u b = some v ∧
      MarkedEdges.applyCut v c = some t ∧ MarkedEdges.countOdd t = MarkedEdges.countOdd s + 4 := by
  cases ha : MarkedEdges.applyCut s a with
  | none => simp [MarkedEdges.checkState, ha] at ok
  | some u =>
    cases hb : MarkedEdges.applyCut u b with
    | none => simp [MarkedEdges.checkState, ha, hb] at ok
    | some v =>
      cases hc : MarkedEdges.applyCut v c with
      | none => simp [MarkedEdges.checkState, ha, hb, hc] at ok
      | some t =>
        simp only [MarkedEdges.checkState, ha, hb, hc, Id.run, pure, beq_iff_eq] at ok
        exact ⟨u, v, t, rfl, hb, hc, ok⟩

/-- A checked three-cut certificate on invariant marks yields a legal ambient improvement. -/
theorem improve_of_certificate {n m : ℕ} {p : List ℕ} {h : Framed n p} {s : MarkedEdges.State}
    (M : MarkModel h m s) {a b c : MarkedEdges.Cut} (ok : MarkedEdges.checkState s a b c = true) :
    HasImprovement n p := by
  obtain ⟨s₁, s₂, s₃, o₁, o₂, o₃, d⟩ := unpack_checked ok
  obtain ⟨u, hu, h₁, M₁, g₁⟩ := M.step o₁
  obtain ⟨v, hv, h₂, M₂, g₂⟩ := M₁.step o₂
  obtain ⟨w, hw, h₃, _, g₃⟩ := M₂.step o₃
  refine ⟨[u, v, w], by simp, ?_, h₃.length_eq, h₃.toWF, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · simp only [applyCuts, List.foldl_cons, List.foldl_nil, List.length_cons, List.length_nil]
    omega

end WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph
