/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Crossing

/-!
# Connectedness of a complete crossing

Starting at the west input, the first six instructions already join the
two top lanes, even for the program which only swaps them. From then on
it suffices to check one instruction at a time. Each layer attaches all
its runs and bottom leads to the top rim. The four exterior leads finish
the connection to the boundary of the rectangle.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

namespace Tile.Run

/-- Translate both ends by the same vector. -/
def shift (v : Point) (r : Run) : Run := ⟨v + r.a, v + r.b⟩

/-- Extend a reached set by traversing runs in order, in either direction. -/
def sweep : List Run → List Point → List Point
  | [], ps => ps
  | r :: rs, ps => sweep rs (if ps.contains r.a then r.b :: ps
      else if ps.contains r.b then r.a :: ps else ps)

/-- A forward sweep, a return and a final forward sweep. -/
def visit (rs : List Run) (ps : List Point) := sweep rs (sweep rs.reverse (sweep rs ps))

/-- A predicate constant along each run. -/
def Constant (rs : List Run) (p : Point → Prop) := ∀ r ∈ rs, p r.a ↔ p r.b

theorem sweep_sound {p : Point → Prop} {rs : List Run} {ps : List Point}
    (h : Constant rs p) (hp : ∀ q ∈ ps, p q) : ∀ q ∈ sweep rs ps, p q := by
  induction rs generalizing ps with
  | nil => exact hp
  | cons r rs ih =>
    rw [Constant, List.forall_mem_cons] at h
    rw [sweep]
    apply ih h.2
    simp only [List.contains_iff_mem]
    split
    · next ha => exact List.forall_mem_cons.mpr ⟨h.1.mp (hp _ ha), hp⟩
    split
    · next hb => exact List.forall_mem_cons.mpr ⟨h.1.mpr (hp _ hb), hp⟩
    exact hp

theorem visit_sound {p : Point → Prop} {rs : List Run} {ps : List Point}
    (h : Constant rs p) (hp : ∀ q ∈ ps, p q) : ∀ q ∈ visit rs ps, p q := by
  have rev : Constant rs.reverse p := fun r hr => h r (List.mem_reverse.mp hr)
  exact sweep_sound h (sweep_sound rev (sweep_sound h hp))

end Tile.Run

namespace Crossing

open Tile Logic

/-- Translate successive layers down by their height, starting at the origin. -/
def bands : List (ℕ × Option Op) → List Tile.Run
  | [] => []
  | (k, op) :: zs => layer k op ++ (bands zs).map (Tile.Run.shift (0, 32))

/-- The internal runs of one patch. Neighboring patches will be joined by
single horizontal or vertical segments. -/
def panel (mask : Option Bool) := leads ++ (bands (layers mask)).map (Tile.Run.shift (0, 32))

/-- Set of lead positions on one rim. -/
def pins (k : ℕ) (y : ℤ) := (List.range k).map fun i => (lane i, y)

private theorem attach {k : ℕ} {op : Option Op} (h : legal k op) :
    let reached := Tile.Run.visit (layer k op) (pins k 0)
    (∀ r ∈ layer k op, r.a ∈ reached) ∧ ∀ q ∈ pins (width k op) 32, q ∈ reached := by
  let ok (a : ℕ) (o : Option Op) :=
    let reached := Tile.Run.visit (layer a o) (pins a 0)
    (∀ r ∈ layer a o, r.a ∈ reached) ∧ ∀ q ∈ pins (width a o) 32, q ∈ reached
  rcases op with _ | ⟨j⟩ | ⟨j⟩
  · have test : ∀ a : Fin 6, legal a.val none → ok a.val none := by unfold ok; decide +kernel
    exact test ⟨k, by simp [legal] at h; omega⟩ h
  · have test : ∀ a : Fin 5, ∀ b : Fin 4, legal a.val (some (.dup b.val)) →
        ok a.val (some (.dup b.val)) := by unfold ok; decide +kernel
    have h' := h
    simp [legal] at h'
    exact test ⟨k, by omega⟩ ⟨j, by omega⟩ h
  · have test : ∀ a : Fin 6, ∀ b : Fin 4, legal a.val (some (.nand b.val)) →
        ok a.val (some (.nand b.val)) := by unfold ok; decide +kernel
    have h' := h
    simp [legal] at h'
    exact test ⟨k, by omega⟩ ⟨j, by omega⟩ h

private theorem through {zs : List (ℕ × Option Op)} {p : Point → Prop} {k : ℕ}
    (valid : ∀ z ∈ zs, legal z.1 z.2 = true)
    (chain : ((k, none) :: zs).IsChain (fun a b => width a.1 a.2 = b.1))
    (h : Tile.Run.Constant (bands zs) p) (top : ∀ q ∈ pins k 0, p q) :
    (∀ r ∈ bands zs, p r.a) ∧
    ∀ q ∈ pins ((zs.getLast?.map (fun z => width z.1 z.2)).getD k)
      (32 * (zs.length : ℤ)), p q := by
  induction zs generalizing k p with
  | nil => simpa [bands] using top
  | cons z zs ih =>
    obtain ⟨u, op⟩ := z
    rw [List.isChain_cons_cons] at chain
    have eq : k = u := chain.1
    subst u
    rw [List.forall_mem_cons] at valid
    rw [bands, Tile.Run.Constant, List.forall_mem_append] at h
    have reach := Tile.Run.visit_sound (rs := layer k op) h.1 top
    have pass := attach (op := op) (k := k) valid.1
    let q (a : Point) := p ((0, 32) + a)
    have next : ∀ a ∈ pins (width k op) 0, q a := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      apply reach _ (pass.2 _ _)
      exact List.mem_map.mpr ⟨j, hj, by simp⟩
    have rest : Tile.Run.Constant (bands zs) q :=
      fun r hr => h.2 _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
    have chain' : ((width k op, none) :: zs).IsChain (fun a b => width a.1 a.2 = b.1) := by
      cases zs with
      | nil => simp
      | cons z zs => rw [List.isChain_cons_cons]; exact List.isChain_cons_cons.mp chain.2
    obtain ⟨covered, bottom⟩ := ih valid.2 chain' rest next
    constructor
    · rw [bands, List.forall_mem_append]
      refine ⟨fun r hr => reach _ (pass.1 _ hr), ?_⟩
      intro r hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      exact covered s hs
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    rw [List.getLast?_cons] at hj
    have eq : ((0, 32) : Point) + (lane j, 32 * (zs.length : ℤ)) =
        (lane j, 32 * (((k, op) :: zs).length : ℤ)) := by simp [Prod.ext_iff]; omega
    rw [← eq]
    apply bottom
    apply List.mem_map.mpr
    refine ⟨j, ?_, rfl⟩
    cases he : zs.getLast? <;> rw [he] at hj <;> exact hj

private theorem first_join (mask : Option Bool) :
    let rs := bands ((layers mask).take 6)
    (36, 0) ∈ Tile.Run.visit rs [(12, 0)] := by
  rcases mask with _ | (_ | _) <;> decide +kernel

private theorem bands_take (zs : List (ℕ × Option Op)) (n : ℕ) :
    bands (zs.take n) ⊆ bands zs := by
  induction zs generalizing n with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨k, op⟩ := z
    cases n with
    | zero => simp [bands]
    | succ n =>
      intro r hr
      rw [List.take_succ_cons, bands, List.mem_append] at hr
      rw [bands, List.mem_append]
      exact hr.imp_right (fun h => List.mem_map.mpr (by
        obtain ⟨s, hs, he⟩ := List.mem_map.mp h; exact ⟨s, ih n hs, he⟩))

/-- All run endpoints and all four outer pins lie in the west input component. -/
theorem connected (mask : Option Bool) (p : Point → Prop) (h : Tile.Run.Constant (panel mask) p)
    (first : p (12, 32)) : (∀ r ∈ panel mask, p r.a) ∧
      p (0, 544) ∧ p (127, 544) ∧ p (64, 0) ∧ p (64, 1087) := by
  rw [Tile.Run.Constant, panel, List.forall_mem_append] at h
  let q (a : Point) := p ((0, 32) + a)
  have const : Tile.Run.Constant (bands (layers mask)) q :=
    fun r hr => h.2 _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have initialRuns : Tile.Run.Constant (bands ((layers mask).take 6)) q :=
    fun r hr => const _ (bands_take _ _ hr)
  have other : q (36, 0) := Tile.Run.visit_sound initialRuns
    (ps := [(12, 0)]) (by simpa using (show q (12, 0) from first)) _ (first_join mask)
  have top : ∀ a ∈ pins 2 0, q a := by
    change ∀ a ∈ [(12, 0), (36, 0)], q a
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨first, other⟩
  obtain ⟨len, head, last, ok, chain⟩ := layers_ok mask
  have init : ((2, none) :: layers mask).IsChain (fun a b => width a.1 a.2 = b.1) := by
    cases he : layers mask with
    | nil => simp
    | cons z zs =>
      rw [he] at head chain
      rw [List.isChain_cons_cons]
      exact ⟨(Option.some.inj head).symm, chain⟩
  obtain ⟨covered, bottom⟩ := through ok init const top
  rw [len, last] at bottom
  change ∀ a ∈ [(12, 1024), (36, 1024)], q a at bottom
  let points : List Point := [(12, 32), (36, 32), (12, 1056), (36, 1056)]
  have seed : ∀ a ∈ points, p a := by
    simp only [points, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
    exact ⟨first, other, bottom (12, 1024) (by simp), bottom (36, 1024) (by simp)⟩
  have reached := Tile.Run.visit_sound (rs := leads) (p := p) h.1 seed
  have check : (∀ r ∈ leads, r.a ∈ Tile.Run.visit leads points) ∧
      (0, 544) ∈ Tile.Run.visit leads points ∧ (127, 544) ∈ Tile.Run.visit leads points ∧
      (64, 0) ∈ Tile.Run.visit leads points ∧ (64, 1087) ∈ Tile.Run.visit leads points := by
    unfold points
    decide +kernel
  refine ⟨?_, reached _ check.2.1, reached _ check.2.2.1, reached _ check.2.2.2.1,
    reached _ check.2.2.2.2⟩
  rw [panel, List.forall_mem_append]
  refine ⟨fun r hr => reached _ (check.1 _ hr), ?_⟩
  intro r hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  exact covered s hs

end Crossing

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
