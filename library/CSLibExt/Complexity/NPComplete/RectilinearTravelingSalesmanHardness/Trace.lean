/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Patch

/-!
# Tracing a patch across its interfaces

There are two tests on the same circuit. For computation each gate must have
one true input. For connectivity all inputs to each gate must have equal
colors. Both tests restrict to a subrectangle and glue across a seam where
the lists of bits agree.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Patch

@[expose] public section

/-- The local test used in a trace. -/
inductive Mode
  /-- Satisfying assignments. -/
  | logic
  /-- Colorings constant on each gate. -/
  | link
  deriving DecidableEq

/-- Apply the local test to a gate. -/
def test (m : Mode) (t : Tile) (v : Cell → Bool) : Prop :=
  match m with
  | .logic => t.accepts v
  | .link => ∀ i j, v (t.read i) = v (t.read j)

/-- Read a list of columns immediately above row `y`. -/
def bits (v : Cell → Bool) (y : ℤ) (l : List ℤ) : List Bool :=
  l.map fun x => v (x, y - 1)

/-- A trace of the gate tests with specified input and output words. -/
def Trace (p : Patch) (m : Mode) (v : Cell → Bool) (x y : List Bool) : Prop :=
  (∀ t ∈ p.gates, test m t v) ∧ bits v 0 p.ins = x ∧ bits v p.h p.outs = y

/-- The relation between words realized by a patch. -/
def Rel (p : Patch) (m : Mode) (x y : List Bool) : Prop := ∃ v, p.Trace m v x y

/-- A valid patch in which a common boundary color forces every internal
signal to have that color. -/
structure Covered (p : Patch) : Prop extends p.Valid where
  /-- No component of signals is disjoint from the boundary. -/
  cover : ∀ {v x y}, p.Trace .link v x y → ∀ b, (∀ a ∈ x, a = b) →
    (∀ a ∈ y, a = b) → ∀ t ∈ p.signals, v t.cell = b

end

variable {p q : Patch} {m : Mode} {v u : Cell → Bool} {x y z : List Bool}

private def pull (a : Cell) (v : Cell → Bool) (c : Cell) := v (a + c)

private theorem shift_test (a : Cell) (t : Tile) :
    test m (shift a t) v ↔ test m t (pull a v) := by
  cases m <;> simp [test, Tile.accepts, Tile.read, pull, shift, add_assoc]

private theorem shift_bits (a : Cell) (l : List ℤ) (h : ℤ) :
    bits (pull a v) h l = bits v (a.2 + h) (offset a.1 l) := by
  cases a
  simp [bits, pull, offset, Function.comp_def, add_sub_assoc]

private theorem shift_top (h : ℤ) (l : List ℤ) (y : ℤ) :
    bits (pull (0, h) v) y l = bits v (h + y) l := by
  rw [shift_bits]
  simp [offset]

private theorem restrict (hp : p.Valid) (ht : p.Trace m v x y)
    (hs : ∀ c ∈ p.cells, u c = v c)
    (hi : bits u 0 p.ins = bits v 0 p.ins)
    (ho : bits u p.h p.outs = bits v p.h p.outs) : p.Trace m u x y := by
  refine ⟨?_, hi.trans ht.2.1, ho.trans ht.2.2⟩
  intro t h
  have he (i : t.shape.Arm) : u (t.read i) = v (t.read i) := by
    rcases hp.source h i with h' | ⟨a, ha, he⟩
    · exact hs _ (by rw [cells, List.map_append]; exact List.mem_append_right _ h')
    rw [← he]
    exact List.map_inj_left.mp hi a ha
  have := ht.1 _ h
  cases m <;> simp only [test, Tile.accepts, he] at * <;> assumption

private theorem split_beside (h : p.h = q.h) (ht : (p.beside q).Trace m v x y) :
    ∃ a b c d, x = a ++ b ∧ y = c ++ d ∧ p.Trace m v a c ∧
      q.Trace m (pull (p.w, 0) v) b d := by
  have ⟨hg, hi, ho⟩ := ht
  simp only [beside, List.forall_mem_append, List.forall_mem_map, shift_test] at hg
  refine ⟨_, _, _, _, ?_, ?_, ⟨hg.1, rfl, rfl⟩, hg.2, rfl, rfl⟩
  · rw [← hi, shift_bits]
    simp [beside, bits]
  · rw [← ho, shift_bits]
    simp [beside, bits, h]

private theorem split_stack (io : p.outs = q.ins) (ht : (p.stack q).Trace m v x z) :
    ∃ y, p.Trace m v x y ∧ q.Trace m (pull (0, p.h) v) y z := by
  have ⟨hg, hi, ho⟩ := ht
  simp only [stack, List.forall_mem_append, List.forall_mem_map, shift_test] at hg
  refine ⟨_, ⟨hg.1, hi, rfl⟩, hg.2, ?_, ?_⟩
  · rw [shift_top, add_zero, io]
  · rw [shift_top]
    exact ho

private theorem join_beside (hp : p.Valid) (hq : q.Valid) (h : p.h = q.h)
    {a b c d : List Bool} (hu : p.Trace m u a c) (hv : q.Trace m v b d) :
    (p.beside q).Rel m (a ++ b) (c ++ d) := by
  let w (r : Cell) := if r.1 < p.w then u r else v (r - (p.w, 0))
  have l (r : Cell) (hr : r.1 < p.w) : w r = u r := ite_eq_left hr
  have r (s : Cell) (hs : 0 ≤ s.1) : pull (p.w, 0) w s = v s := by
    simp [pull, w, not_lt.mpr hs]
  have pa := hp.cols
  have qa := hq.cols
  rw [List.forall_mem_append] at pa qa
  have hl : p.Trace m w a c := restrict hp hu (fun s hs => l _ (hp.bounds _ hs).2.1)
    (List.map_inj_left.mpr fun x hx => l _ (pa.1 x hx).2)
    (List.map_inj_left.mpr fun x hx => l _ (pa.2 x hx).2)
  have hr : q.Trace m (pull (p.w, 0) w) b d := restrict hq hv
    (fun s hs => r _ (hq.bounds _ hs).1)
    (List.map_inj_left.mpr fun x hx => r _ (qa.1 x hx).1)
    (List.map_inj_left.mpr fun x hx => r _ (qa.2 x hx).1)
  refine ⟨w, ?_, ?_, ?_⟩
  · simp only [beside, List.forall_mem_append, List.forall_mem_map, shift_test]
    exact ⟨hl.1, hr.1⟩
  · rw [← hl.2.1, ← hr.2.1, shift_bits]
    simp [beside, bits]
  · rw [← hl.2.2, ← hr.2.2, shift_bits]
    simp [beside, bits, h]

private theorem join_stack (hp : p.Valid) (hq : q.Valid) (io : p.outs = q.ins)
    (hu : p.Trace m u x y) (hv : q.Trace m v y z) : (p.stack q).Rel m x z := by
  let w (r : Cell) := if r.2 < p.h then u r else v (r - (0, p.h))
  have l (r : Cell) (hr : r.2 < p.h) : w r = u r := ite_eq_left hr
  have r (s : Cell) (hs : 0 ≤ s.2) : pull (0, p.h) w s = v s := by
    simp [pull, w, not_lt.mpr hs]
  have hl : p.Trace m w x y := restrict hp hu (fun s hs => l _ (hp.bounds _ hs).2.2.2)
    (List.map_inj_left.mpr fun x _ => l _ (by simp; have := hp.dims; omega))
    (List.map_inj_left.mpr fun x _ => l _ (by simp))
  have hr : q.Trace m (pull (0, p.h) w) y z := restrict hq hv
    (fun s hs => r _ (hq.bounds _ hs).2.2.1) (by
      rw [shift_top, add_zero, ← io, hl.2.2, io, hv.2.1])
    (List.map_inj_left.mpr fun x _ => r _ (by simp; have := hq.dims; omega))
  refine ⟨w, ?_, hl.2.1, ?_⟩
  · simp only [stack, List.forall_mem_append, List.forall_mem_map, shift_test]
    exact ⟨hl.1, hr.1⟩
  · rw [← hr.2.2, shift_top]
    rfl

/-- The relation of two valid patches of equal height placed side by side
is the concatenation of the two relations. -/
public theorem rel_beside (hp : p.Valid) (hq : q.Valid) (h : p.h = q.h) :
    (p.beside q).Rel m x y ↔
      ∃ a b c d, x = a ++ b ∧ y = c ++ d ∧ p.Rel m a c ∧ q.Rel m b d := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨a, b, c, d, rfl, rfl, hl, hr⟩ := split_beside h hu
    exact ⟨a, b, c, d, rfl, rfl, ⟨_, hl⟩, ⟨_, hr⟩⟩
  · rintro ⟨a, b, c, d, rfl, rfl, ⟨_, hl⟩, ⟨_, hr⟩⟩
    exact join_beside hp hq h hl hr

/-- Valid patches with matching exposed columns compose as relations. -/
public theorem rel_stack (hp : p.Valid) (hq : q.Valid) (io : p.outs = q.ins) :
    (p.stack q).Rel m x z ↔ ∃ y, p.Rel m x y ∧ q.Rel m y z := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨y, hl, hr⟩ := split_stack io hu
    exact ⟨y, ⟨_, hl⟩, ⟨_, hr⟩⟩
  · rintro ⟨y, ⟨_, hl⟩, ⟨_, hr⟩⟩
    exact join_stack hp hq io hl hr

private theorem cover_append {a : Cell} {b : Bool}
    (hl : ∀ t ∈ p.signals, v t.cell = b)
    (hr : ∀ t ∈ q.signals, pull a v t.cell = b) :
    ∀ t ∈ p.signals ++ q.signals.map (shift a), v t.cell = b := by
  rw [List.forall_mem_append, List.forall_mem_map]
  exact ⟨hl, hr⟩

/-- Coverage is preserved by horizontal composition at equal heights. -/
public theorem Covered.beside (hp : p.Covered) (hq : q.Covered) (h : p.h = q.h) :
    (p.beside q).Covered := by
  refine ⟨hp.toValid.beside hq.toValid h, ?_⟩
  intro v x y ht b hx hy
  obtain ⟨a, c, d, e, rfl, rfl, hl, hr⟩ := split_beside h ht
  rw [List.forall_mem_append] at hx hy
  exact cover_append (hp.cover hl _ hx.1 hy.1) (hq.cover hr _ hx.2 hy.2)

/-- Coverage is preserved by stacking covered patches at equal widths and
matching columns if any common boundary color propagates to their seam. -/
public theorem Covered.stack (hp : p.Covered) (hq : q.Covered) (w : p.w = q.w)
    (io : p.outs = q.ins)
    (h : ∀ {x y z}, p.Rel .link x y → q.Rel .link y z → ∀ b, (∀ a ∈ x, a = b) →
      (∀ a ∈ z, a = b) → ∀ a ∈ y, a = b) : (p.stack q).Covered := by
  refine ⟨hp.toValid.stack hq.toValid w io, ?_⟩
  intro v x z ht b hx hz
  obtain ⟨y, hl, hr⟩ := split_stack io ht
  have hy := h ⟨_, hl⟩ ⟨_, hr⟩ _ hx hz
  exact cover_append (hp.cover hl _ hx hy) (hq.cover hr _ hy hz)

open BitstringEncoding

/-- Stack two covered patches of equal width with matching columns, no outer
inputs or outputs and at least one gate between them. If every coloring trace
is monochromatic at the seam, tour existence is equivalent to a logic trace. -/
public theorem close (hp : p.Covered) (hq : q.Covered) (w : p.w = q.w) (io : p.outs = q.ins)
    (hi : p.ins = []) (ho : q.outs = []) (hg : (p.stack q).gates ≠ [])
    (h : ∀ y, p.Rel .link [] y → q.Rel .link y [] → ∃ b, ∀ a ∈ y, a = b) :
    rectilinearTravelingSalesmanDec (bitEncode (cloud (field (p.stack q).gates
      (p.stack q).signals))) = true ↔ ∃ y, p.Rel .logic [] y ∧ q.Rel .logic y [] := by
  rw [← rel_stack hp.toValid hq.toValid io]
  have hc (v : Cell → Bool) (m : Mode) :
      (p.stack q).Trace m v [] [] ↔ ∀ t ∈ (p.stack q).gates, test m t v := by
    simp [Trace, stack, bits, hi, ho]
  rw [(hp.toValid.stack hq.toValid w io).tour_iff hi ho hg]
  · exact exists_congr fun v => (hc v .logic).symm
  · intro v hv
    obtain ⟨y, hl, hr⟩ := split_stack io ((hc v .link).mpr hv)
    obtain ⟨b, hy⟩ := h _ ⟨_, hl⟩ ⟨_, hr⟩
    exact ⟨b, cover_append (hp.cover hl _ (by simp) hy) (hq.cover hr _ hy (by simp))⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Patch
