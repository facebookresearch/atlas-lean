/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.TranspositionOddCycles
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Group

/-!
# Crossing the gaps of a backward triple

In a framed permutation, every sector of a backward triple has a crossing: it contains a position
other than the triple's three marks whose alternating successor lies in a different sector.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph

open Equiv Equiv.Perm MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

private def inArc {m : ℕ} (a b z : Fin m) : Prop :=
  if a.val < b.val then a.val ≤ z.val ∧ z.val < b.val else a.val ≤ z.val ∨ z.val < b.val

private theorem Framed.gray_transitive {n : ℕ} {w : List ℕ} (h : Framed n w) (a b : Fin (n + 2)) :
    (h.cyc * finRotate (n + 2)).SameCycle a b := by
  have all (z : Fin (n + 2)) : finRotate (n + 2) z ≠ z :=
    mem_support.1 (by rw [support_finRotate]; simp)
  have hc := isCycle_finRotate.sameCycle (all (h.toPerm a)) (all (h.toPerm b))
  have key : h.cyc * finRotate (n + 2) = h.toPerm⁻¹ * finRotate (n + 2) * h.toPerm := by
    unfold Framed.cyc; group
  rw [key]
  simpa using hc.conj (g := h.toPerm⁻¹)

private theorem Framed.crossing {n : ℕ} {w : List ℕ} (h : Framed n w) {a b : Fin (n + 2)}
    (hne : a ≠ b) (hb : h.cyc b = a) :
    ∃ t : Fin (n + 2), t ≠ a ∧ inArc a b t ∧ ¬ inArc a b (h.cyc t) := by
  classical
  have ne : a.val ≠ b.val := fun e => hne (Fin.ext e)
  have ha : inArc a b a := by unfold inArc; split_ifs <;> omega
  have hnot : ¬ inArc a b b := by unfold inArc; split_ifs <;> omega
  let θ := h.cyc * finRotate (n + 2)
  have escape : ∃ s, inArc a b s ∧ ¬ inArc a b (θ s) := by
    by_contra! inv
    obtain ⟨k, hk⟩ := (h.gray_transitive a b).exists_nat_pow_eq
    have keep (j : ℕ) : inArc a b ((θ ^ j) a) := by
      induction j with
      | zero => simpa only [pow_zero, Perm.one_apply] using ha
      | succ j ih => rw [pow_succ', Perm.mul_apply]; exact inv _ ih
    exact hnot (hk ▸ keep k)
  obtain ⟨s, hs, out⟩ := escape
  let t := finRotate (n + 2) s
  change ¬ inArc a b (h.cyc t) at out
  have htb : t ≠ b := fun eq => out (by rwa [eq, hb])
  have htv : t.val ≠ b.val := fun eq => htb (Fin.ext eq)
  have tv : t.val = if s.val = n + 1 then 0 else s.val + 1 := by
    simpa only [Fin.ext_iff, Fin.val_last] using coe_finRotate (n := n + 1) s
  refine ⟨t, ?_, ?_, out⟩
  · intro eq
    have eq' : t.val = a.val := congrArg Fin.val eq
    unfold inArc at hs
    split_ifs at * <;> omega
  · unfold inArc at hs ⊢
    split_ifs at * <;> omega

/-- The index of one of the three arcs cut out by the ordered marks `a`, `b`, `c`. -/
def sector {m : ℕ} (a b c t : Fin m) : Fin 3 :=
  if a < t ∧ t < b then 0 else if b < t ∧ t < c then 1 else 2

/-- Each gap of a backward triple contains an edge whose successor lies outside that gap. -/
theorem Framed.sector_escapes {n : ℕ} {p : List ℕ} (h : Framed n p)
    {a b c : Fin (n + 2)} (hab : a < b) (hbc : b < c)
    (hba : h.cyc b = a) (hcb : h.cyc c = b) (hac : h.cyc a = c) (r : Fin 3) :
    ∃ t : Fin (n + 2), t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ sector a b c t = r ∧ sector a b c (h.cyc t) ≠ r := by
  have away {t : Fin (n + 2)} (h1 : t ≠ a) (h2 : t ≠ b) (h3 : t ≠ c) :
      h.cyc t ≠ a ∧ h.cyc t ≠ b ∧ h.cyc t ≠ c :=
    ⟨fun e => h2 (h.cyc.injective (e.trans hba.symm)),
        fun e => h3 (h.cyc.injective (e.trans hcb.symm)),
      fun e => h1 (h.cyc.injective (e.trans hac.symm))⟩
  have cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · obtain ⟨t, hn, hi, ho⟩ := h.crossing hab.ne hba
    obtain ⟨hl, hu⟩ : a ≤ t ∧ t < b := by
      simpa only [Fin.le_def, Fin.lt_def, inArc, show a.val < b.val from hab, ↓reduceIte] using hi
    have ha : a < t := lt_of_le_of_ne hl hn.symm
    exact ⟨t, hn, hu.ne, (hu.trans hbc).ne, by simp [sector, ha, hu], by
      unfold sector inArc at *
      split_ifs at * <;> omega⟩
  · obtain ⟨t, hn, hi, ho⟩ := h.crossing hbc.ne hcb
    obtain ⟨hl, hu⟩ : b ≤ t ∧ t < c := by
      simpa only [Fin.le_def, Fin.lt_def, inArc, show b.val < c.val from hbc, ↓reduceIte] using hi
    have hb : b < t := lt_of_le_of_ne hl hn.symm
    exact ⟨t, (hab.trans hb).ne', hn, hu.ne, by simp [sector, hb.not_gt, hb, hu], by
      unfold sector inArc at *
      split_ifs at * <;> omega⟩
  · obtain ⟨t, hn, hi, ho⟩ := h.crossing (hab.trans hbc).ne' hac
    have loc : c < t ∨ t < a := by
      unfold inArc at hi
      split_ifs at hi <;> omega
    have h1 : t ≠ a := by omega
    have h2 : t ≠ b := by omega
    obtain ⟨e1, e2, e3⟩ := away h1 h2 hn
    refine ⟨t, h1, h2, hn, ?_, ?_⟩
    · unfold sector; split_ifs <;> omega
    · unfold inArc at ho
      unfold sector
      split_ifs at * <;> omega

end WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph
