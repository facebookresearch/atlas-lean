/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.FaceIncidence
public import Mathlib.Data.Multiset.UnionInter
import Mathlib.Tactic.FinCases

/-!
# Connectivity through shared sides

Suppose a coloring gives the same color to faces across every
edge. Each quadrant inherits a color from its unique incident
face. At a vertex the colors of consecutive quadrants agree,
either within one sector or across a shared side. Vertex connectivity
then makes the face coloring constant.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
open StatMech.Onsager
open scoped Fin.CommRing

variable {V : Finset ℕ} {F : Multiset (List Step)} {l r : List Step}
  {a b : Step} {v : ℕ} {i : Fin 4}

/-- The outgoing ray names a quadrant of the sector. -/
theorem Step.first_sector (a : Step) : (a.edge.src, a.edge.dir) ∈ a.sectors := by
  simp [sectors]

/-- The quadrant clockwise of the reversed arrival belongs to the
sector of a nonreversing turn. -/
theorem Step.last_sector (h : a.edge.dir ≠ a.arrive + 2) :
    (a.edge.src, a.arrive + 1) ∈ a.sectors := by
  have ht : ∀ p q : Fin 4, q ≠ p + 2 →
      p + 1 = q ∨ (ons_turnPow p q ≠ 1 ∧ p + 1 = q + 1) ∨
      (ons_turnPow p q ≠ 1 ∧ ons_turnPow p q ≠ 0 ∧ p + 1 = q + 2) := by decide
  rcases ht _ _ h with e | ⟨h₁, e⟩ | ⟨h₁, h₂, e⟩
  · rw [e]
    exact a.first_sector
  · simp [sectors, turn, h₁, e]
  · simp [sectors, turn, h₁, h₂, e]

/-- Moving one quadrant clockwise stays in the same sector unless
we cross its outgoing side. -/
theorem Step.clockwise (h : (v, i) ∈ a.sectors) :
    v = a.edge.src ∧ (i = a.edge.dir ∨ (v, i - 1) ∈ a.sectors) := by
  have e : ∀ i : Fin 4, i + 2 - 1 = i + 1 := by decide
  simp only [sectors] at h ⊢
  split_ifs at h <;> simp_all <;> grind

/-- Every step on a face has a successor there sharing the final
vertex and heading, with no immediate reversal. -/
theorem Face.next (hf : Face l) (ha : a ∈ l) :
    ∃ b ∈ l, a.finish = b.start ∧ b.edge.dir ≠ b.arrive + 2 := by
  obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp ha
  have hn : Face (a :: (q ++ p)) := hf.rotate
  obtain ⟨x, hx⟩ := hn.cycle
  rw [Trace] at hx
  obtain ⟨rfl, ha, ht⟩ := hx
  have hp : ∀ b ∈ a :: (q ++ p), b ∈ p ++ a :: q := by simp; grind
  cases he : q ++ p with
  | nil =>
    rw [he] at ht
    exact ⟨a, hp _ List.mem_cons_self, ht, ha⟩
  | cons b l =>
    rw [he, Trace] at ht
    exact ⟨b, hp _ (by simp [he]), ht.1, ht.2.1⟩

/-- Listing four quadrants per vertex of a finite set gives no repeats. -/
theorem quadrants_nodup (V : Finset ℕ) : (V.val.bind quadrants).Nodup := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert v V hv ih =>
    rw [Finset.insert_val_of_notMem hv, Multiset.cons_bind, Multiset.nodup_add]
    refine ⟨?_, ih, Multiset.disjoint_left.mpr ?_⟩
    · simp [quadrants, Multiset.insert_eq_cons]
    rintro ⟨x, i⟩ hx hy
    obtain ⟨w, hw, he⟩ := Multiset.mem_bind.mp hy
    change w ∈ V at hw
    simp [quadrants] at hx he
    grind

namespace Disk

/-- In a disk, no quadrant occurs twice among all face sectors. -/
theorem unique_sectors (h : Disk V F) : ((steps F).bind Step.sectors).Nodup := by
  rw [h.cover]
  exact quadrants_nodup V

/-- Two faces of a disk with steps occupying the same quadrant coincide. -/
theorem same_face (h : Disk V F) (hl : l ∈ F) (hr : r ∈ F) (ha : a ∈ l) (hb : b ∈ r)
    (hx : (v, i) ∈ a.sectors) (hy : (v, i) ∈ b.sectors) : l = r := by
  by_contra hn
  have hd := h.unique_sectors
  rw [steps, ← Multiset.cons_erase hl, Multiset.cons_bind, Multiset.add_bind] at hd
  exact Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add hd)
    (Multiset.mem_bind.mpr ⟨a, Multiset.mem_coe.mpr ha, hx⟩)
    (Multiset.mem_bind.mpr ⟨b, mem_steps.mpr ⟨r, (Multiset.mem_erase_of_ne (Ne.symm hn)).mpr hr,
      hb⟩, hy⟩)

/-- Every face coloring by two colors agreeing across reversed sides
is constant throughout a disk. -/
theorem dual_connected (h : Disk V F) (c : List Step → Bool)
    (hc : ∀ l ∈ F, ∀ r ∈ F, ∀ a ∈ l, ∀ b ∈ r, b.edge = a.edge.rev → c l = c r) :
    ∃ k, ∀ l ∈ F, c l = k := by
  classical
  let shade (v : ℕ) (i : Fin 4) : Bool :=
    decide (∃ l ∈ F, c l = true ∧ ∃ a ∈ l, (v, i) ∈ a.sectors)
  have color {v i l a} (hl : l ∈ F) (ha : a ∈ l) (hq : (v, i) ∈ a.sectors) :
      shade v i = c l := by
    apply Bool.eq_iff_iff.mpr
    unfold shade
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨r, hr, e, b, hb, hq'⟩
      rwa [h.same_face hl hr ha hb hq hq']
    exact fun e => ⟨l, hl, e, a, ha, hq⟩
  have around (v : ℕ) (hv : v ∈ V) (i : Fin 4) : shade v i = shade v (i - 1) := by
    have hx : (v, i) ∈ (steps F).bind Step.sectors := by
      rw [h.cover]
      refine Multiset.mem_bind.mpr ⟨v, hv, ?_⟩
      fin_cases i <;> simp [quadrants]
    obtain ⟨a, ha, hq⟩ := Multiset.mem_bind.mp hx
    obtain ⟨l, hl, ha⟩ := mem_steps.mp ha
    rw [color hl ha hq]
    obtain ⟨rfl, rfl | h'⟩ := Step.clockwise hq
    · obtain ⟨r, hr, b, hb, he⟩ := h.mate hl ha
      have hm := Multiset.mem_of_mem_erase hr
      obtain ⟨d, hd, ht, hn⟩ := (h.face _ hm).next hb
      rw [hc _ hl _ hm _ ha _ hb he]
      have hp : (a.edge.src, a.edge.dir - 1) ∈ d.sectors := by
        have e := Step.last_sector hn
        change (d.start.1, d.start.2 + 1) ∈ d.sectors at e
        rw [← ht, Step.finish, he, Dart.rev] at e
        simpa only [show ∀ j : Fin 4, j + 2 + 1 = j - 1 by decide] using e
      exact (color hm hd hp).symm
    exact (color hl ha h').symm
  have eq (v : ℕ) (hv : v ∈ V) (i : Fin 4) : shade v 0 = shade v i := by
    have h₁ : shade v 1 = shade v 0 := around v hv 1
    have h₂ : shade v 2 = shade v 1 := around v hv 2
    have h₃ : shade v 3 = shade v 2 := around v hv 3
    fin_cases i
    · rfl
    · exact h₁.symm
    · exact (h₂.trans h₁).symm
    · exact (h₃.trans (h₂.trans h₁)).symm
  have e {l a} (hl : l ∈ F) (ha : a ∈ l) : shade a.edge.src 0 = c l :=
    (eq _ (h.source (mem_steps.mpr ⟨l, hl, ha⟩)) _).trans (color hl ha a.first_sector)
  have he (d : Dart) (hd : d ∈ darts F) : shade d.src 0 = shade d.dst 0 := by
    obtain ⟨l, hl, a, ha, rfl⟩ := mem_darts.mp hd
    obtain ⟨b, hb, ht, -⟩ := (h.face _ hl).next ha
    rw [e hl ha, show a.edge.dst = b.edge.src from congrArg Prod.fst ht, e hl hb]
  obtain ⟨b, hb⟩ := h.connected (fun v => shade v 0) he
  refine ⟨b, fun l hl => ?_⟩
  cases l with
  | nil => simpa [rotation] using (h.face _ hl).angle
  | cons a l =>
    exact (e hl List.mem_cons_self).symm.trans (hb _ (h.source
      (mem_steps.mpr ⟨_, hl, List.mem_cons_self⟩)))

end Disk

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
