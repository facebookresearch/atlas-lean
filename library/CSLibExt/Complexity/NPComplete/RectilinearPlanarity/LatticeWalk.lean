/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Corners
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.CoordinateOrder
import Mathlib.Tactic.FinCases

/-!
# Cyclic indexing of unit steps

Record the lattice site and both headings of a turn. A list with
matching endpoints gives a cyclic direction sequence whose prefix
positions are the listed sites translated to start at the origin.
Distinct sites and length at least three exclude immediate reversals.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open StatMech.Onsager StatMech.Onsager.BaseCase
open StatMech.Onsager.GeneralUmlaufsatz

open StatMech.Onsager.NoDoubleWind
open scoped Fin.CommRing

/-- A turn followed by one unit step. -/
structure Foot where
  /-- Site of the turn. -/
  site : ℤ × ℤ
  /-- Heading before the turn. -/
  enter : Fin 4
  /-- Heading after the turn. -/
  leave : Fin 4
  deriving DecidableEq

/-- Site and heading just before the turn. -/
def Foot.start (a : Foot) := (a.site, a.enter)

/-- Site and heading after the unit step. -/
def Foot.stop (a : Foot) := (a.site + stepOf a.leave, a.leave)

/-- Signed quarter turn, using the convention of `ons_turnPow` on reversals. -/
def Foot.angle (a : Foot) : ℤ := ons_turnPow a.enter a.leave

/-- Matching sites and headings along a list of unit steps. -/
def Follow : List Foot → (ℤ × ℤ) × Fin 4 → (ℤ × ℤ) × Fin 4 → Prop
  | [], x, y => x = y
  | a :: l, x, y => x = a.start ∧ Follow l a.stop y

variable {l r : List Foot} {x y z : (ℤ × ℤ) × Fin 4}

/-- Concatenate matching walks. -/
theorem Follow.join (h : Follow l x y) (g : Follow r y z) : Follow (l ++ r) x z := by
  induction l generalizing x with
  | nil => rw [Follow] at h; simpa [h]
  | cons a l ih =>
    rw [Follow] at h
    exact ⟨h.1, ih h.2⟩

private theorem Follow.first (h : Follow l x y) (hl : 0 < l.length) :
    l[0].start = x := by
  cases l with
  | nil => simp at hl
  | cons a t => rw [Follow] at h; exact h.1.symm

private theorem Follow.index (h : Follow l x y) (i : ℕ) (hi : i < l.length) :
    l[i].stop = if h : i + 1 < l.length then l[i + 1].start else y := by
  induction l generalizing x i with
  | nil => simp at hi
  | cons a l ih =>
    rw [Follow] at h
    cases i with
    | zero =>
      split
      next h' => exact (h.2.first (by simp at h'; omega)).symm
      next h' =>
        have hl : l = [] := by simpa using h'
        subst l
        exact h.2
    | succ i =>
      simpa only [List.getElem_cons_succ, List.length_cons, Nat.succ_lt_succ_iff] using
        ih h.2 i (by simpa using hi)

/-- Each step of a nonempty closed walk ends where its cyclic successor starts, with
matching headings. -/
theorem Follow.cyclic [NeZero l.length] (h : Follow l x x) (i : Fin l.length) :
    (l.get i).stop = (l.get (i + 1)).start := by
  rw [List.get_eq_getElem, List.get_eq_getElem, h.index]
  have he : (i + 1).val = (i.val + 1) % l.length := by
    simp [Fin.val_add, Nat.add_mod_mod]
  split
  next hi => simp only [he, Nat.mod_eq_of_lt hi]
  next hi =>
    have hv : i.val + 1 = l.length := by omega
    simp only [he, hv, Nat.mod_self]
    exact (h.first (NeZero.pos _)).symm

private theorem shift_eq {n : ℕ} [NeZero n] (p : Fin n → ℤ × ℤ)
    (d : Fin n → Fin 4) (h : ∀ i, p (i + 1) = p i + stepOf (d i))
    (hc : ∑ i, stepOf (d i) = 0) (i : Fin n) : pos d i = p i - p 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  induction i using Fin.induction with
  | zero => rw [pos_zero, sub_self]
  | succ i ih =>
    rw [← Fin.coeSucc_eq_succ, pos_succ _ hc, h, ih]
    abel

/-- Constancy of a site coloring along unit steps off a prescribed list. -/
def Stable (l : List Foot) (f : ℤ × ℤ → ZMod 2) : Prop :=
  ∀ p i, p ∉ l.map Foot.site → p + stepOf i ∉ l.map Foot.site → f p = f (p + stepOf i)

/-- For a simple closed walk of at least three unit steps, the total turn is four or
minus four. A stable coloring and a color `c` exist such that, at any step where all
unused rays have neighbors off the walk of one color `p`, the angle is minus one if `p =
c` and one otherwise. -/
theorem Follow.polygon (h : Follow l x x) (hs : (l.map Foot.site).Nodup)
    (hn : 3 ≤ l.length) :
    ((l.map Foot.angle).sum = 4 ∨ (l.map Foot.angle).sum = -4) ∧
      ∃ f c, Stable l f ∧ ∀ a ∈ l, ∀ p,
        (∀ i, i ≠ a.enter + 2 → i ≠ a.leave →
          a.site + stepOf i ∉ l.map Foot.site ∧ f (a.site + stepOf i) = p) →
        a.angle = if p = c then -1 else 1 := by
  let _ : NeZero l.length := ⟨by omega⟩
  let d (i : Fin l.length) := (l.get i).leave
  let u (i : Fin l.length) := (l.get i).site
  have hstep (i) : u (i+1) = u i + stepOf (d i) := congrArg Prod.fst (h.cyclic i).symm
  have hdir (i) : (l.get (i+1)).enter = d i := congrArg Prod.snd (h.cyclic i).symm
  have hc : ∑ i, stepOf (d i) = 0 := by
    have he (i) : stepOf (d i) = u (i+1) - u i := by rw [hstep, add_sub_cancel_left]
    simp only [he, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) u)
  have hp := shift_eq u d hstep hc
  have hu : Function.Injective u := by
    intro i j he
    have hh := List.nodup_iff_injective_get.mp hs
    have he' := @hh ⟨i.val, by simp⟩ ⟨j.val, by simp⟩ (by
      simpa only [u, List.get_eq_getElem, List.getElem_map] using he)
    exact Fin.ext (congrArg (@Fin.val (l.map Foot.site).length) he')
  have hi : Function.Injective (pos d) := by
    intro i j he
    rw [hp, hp, sub_left_inj] at he
    exact hu he
  have hnu (i) : d (i + 1) ≠ d i + 2 := by
    intro he
    have htwo : i + 1 + 1 = i := by
      apply hu
      rw [hstep, hstep, he, add_assoc,
        show ∀ j : Fin 4, stepOf j + stepOf (j + 2) = 0 by decide, add_zero]
    rw [add_assoc, add_eq_left] at htwo
    have : (1 + 1 : Fin l.length).val = 2 := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < l.length by omega),
        Nat.mod_eq_of_lt (show 1 + 1 < l.length by omega)]
    rw [htwo] at this
    contradiction
  constructor
  · have he : (l.map Foot.angle).sum = ∑ i, ons_turnPow (d i) (d (i+1)) := by
      have hm : (l.map Foot.angle).sum = ∑ i, (l.get i).angle := by
        rw [← List.sum_ofFn, ← Function.comp_def Foot.angle l.get, ← List.map_ofFn,
          List.ofFn_get]
      rw [hm, ← Equiv.sum_comp (Equiv.addRight (1 : Fin l.length)) (fun i => (l.get i).angle)]
      exact Finset.sum_congr rfl fun i _ => by
        change ons_turnPow (l.get (i+1)).enter (d (i+1)) = _
        rw [hdir]
    rw [he]
    exact turnSum_eq_four_or_neg_four d hc hi hn hnu
  have off (z) (hz : z ∉ l.map Foot.site) (i) : pos d i ≠ z - u 0 := by
    rw [hp, ne_eq, sub_left_inj]
    exact fun e => hz (List.mem_map.mpr ⟨_, l.get_mem i, e⟩)
  refine ⟨fun z => siteParity d (z - u 0), StatMech.Onsager.Orientation.leftParity d 0,
    ?_, ?_⟩
  · intro z i hz hw
    exact parity_along_path hc (.single ⟨off _ hz, off _ hw, i, by abel⟩)
  · intro a ha p hh
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    obtain ⟨j, rfl⟩ := (Equiv.addRight (1 : Fin l.length)).surjective i
    change ons_turnPow (l.get (j+1)).enter (d (j+1)) = _
    rw [hdir]
    apply junction_turn hc hi hn hnu
    intro k hk hl
    change ∀ k, k ≠ (l.get (j+1)).enter + 2 → k ≠ d (j+1) →
      u (j+1) + stepOf k ∉ l.map Foot.site ∧ siteParity d (u (j+1) + stepOf k - u 0) = p at hh
    rw [hdir] at hh
    obtain ⟨hx, hy⟩ := hh k hk hl
    rw [hp, show u (j+1) - u 0 + stepOf k = u (j+1) + stepOf k - u 0 by abel]
    exact ⟨off _ hx, hy⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
