/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Field

/-!
# Rectangular pieces of a grid circuit

An input comes from a signal just above the rectangle. An output is a signal
in the last row. In both cases the corresponding address points south. Joining
rectangles cancels the two copies of the common interface in a multiset equality.
Gates of arity other than two lie on a sublattice of pitch six, so no two of
them read the same input.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

/-- A rectangle with lists of input and output columns and separate lists of
constraint and signal tiles. -/
structure Patch where
  /-- Width in cells. -/
  w : ℤ
  /-- Height in cells. -/
  h : ℤ
  /-- Input columns at row -1. -/
  ins : List ℤ
  /-- Output columns at row `h - 1`. -/
  outs : List ℤ
  /-- Constraint tiles. -/
  gates : List Tile
  /-- Signal tiles. -/
  signals : List Tile

namespace Patch

/-- Translate a tile. -/
def shift (a : Cell) (t : Tile) : Tile := {t with cell := a + t.cell}

/-- Translate columns by the same offset. -/
def offset (a : ℤ) (l : List ℤ) := l.map (a + ·)

/-- Put rectangles of equal height side by side. -/
def beside (p q : Patch) : Patch :=
  ⟨p.w + q.w, p.h, p.ins ++ offset p.w q.ins, p.outs ++ offset p.w q.outs,
    p.gates ++ q.gates.map (shift (p.w, 0)), p.signals ++ q.signals.map (shift (p.w, 0))⟩

/-- Stack rectangles of equal width, with the first above the second. -/
def stack (p q : Patch) : Patch :=
  ⟨p.w, p.h + q.h, p.ins, q.outs,
    p.gates ++ q.gates.map (shift (0, p.h)), p.signals ++ q.signals.map (shift (0, p.h))⟩

/-- All the addresses of the listed gates or signals, with multiplicities. -/
def addresses (l : List Tile) (b : Bool) : List Pin :=
  l.flatMap fun t => (List.finRange t.shape.arity).map (t.pin b)

/-- The downward-pointing addresses of a horizontal interface above row `y`. -/
def line (y : ℤ) (l : List ℤ) : List Pin := l.map fun x => ((x, y - 1), 2)

/-- All cells occupied by the patch. -/
def cells (p : Patch) := (p.gates ++ p.signals).map Tile.cell

/-- The rectangle has dimensions divisible by six and positive height. Its
interface columns and occupied cells lie within bounds. No cell is repeated.
Nonbinary gates have both coordinates congruent to two modulo six. Every
address is balanced, counting the inputs as additional signal addresses and
the outputs as additional gate addresses. -/
structure Valid (p : Patch) : Prop where
  /-- Dimensions of the rectangle. -/
  dims : 0 ≤ p.w ∧ 0 < p.h ∧ p.w % 6 = 0 ∧ p.h % 6 = 0
  /-- All exposed columns are in bounds. -/
  cols : ∀ x ∈ p.ins ++ p.outs, 0 ≤ x ∧ x < p.w
  /-- Distinct tile locations. -/
  nodup : p.cells.Nodup
  /-- All tile locations are in bounds. -/
  bounds : ∀ x ∈ p.cells, 0 ≤ x.1 ∧ x.1 < p.w ∧ 0 ≤ x.2 ∧ x.2 < p.h
  /-- Nonbinary gate positions. -/
  space : ∀ t ∈ p.gates, t.shape.arity ≠ 2 → t.cell.1 % 6 = 2 ∧ t.cell.2 % 6 = 2
  /-- The two multisets of addresses agree. -/
  balance : (addresses p.gates false ++ line p.h p.outs).Perm
    (addresses p.signals true ++ line 0 p.ins)

end Patch

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

end

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Patch

variable {p q : Patch}

private theorem pins_mem (l : List Tile) (b : Bool) (k : Pin) :
    k ∈ addresses l b ↔ k ∈ pins l b := by
  simp [addresses, pins, List.mem_flatMap, List.mem_finRange]

private def move (a : Cell) (k : Pin) : Pin := (a + k.1, k.2)

private theorem shift_addresses (a : Cell) (l : List Tile) (b : Bool) :
    addresses (l.map (shift a)) b = (addresses l b).map (move a) := by
  simp only [addresses, List.flatMap_map, List.map_flatMap, List.map_map]
  apply List.flatMap_congr
  intro t _
  apply List.map_congr_left
  intro i _
  cases b <;> simp [Function.comp_def, move, shift, Tile.pin, Tile.read, add_assoc]

private theorem shift_line (a : Cell) (y : ℤ) (l : List ℤ) :
    (line y l).map (move a) = line (a.2 + y) (offset a.1 l) := by
  cases a
  simp [line, offset, List.map_map, Function.comp_def, move, add_sub_assoc]

private theorem add_balance (hp : Valid p) (hq : Valid q) (a : Cell) :
    (↑(addresses (p.gates ++ q.gates.map (shift a)) false) : Multiset Pin) +
      ↑(line p.h p.outs) + ↑(line (a.2 + q.h) (offset a.1 q.outs)) =
    ↑(addresses (p.signals ++ q.signals.map (shift a)) true) +
      ↑(line 0 p.ins) + ↑(line a.2 (offset a.1 q.ins)) := by
  have ha := (Multiset.coe_eq_coe.mpr hp.balance)
  have hb := (Multiset.coe_eq_coe.mpr (hq.balance.map (move a)))
  have app (l r : List Tile) (b : Bool) :
      addresses (l ++ r) b = addresses l b ++ addresses r b := List.flatMap_append
  simp only [List.map_append, shift_line, add_zero, ← shift_addresses, ← Multiset.coe_add] at ha hb
  rw [app, app, ← Multiset.coe_add, ← Multiset.coe_add]
  calc
    _ = (↑(addresses p.gates false) + ↑(line p.h p.outs) : Multiset Pin) +
        (↑(addresses (q.gates.map (shift a)) false) + ↑(line (a.2 + q.h) (offset a.1 q.outs))) :=
      by ac_rfl
    _ = _ := by rw [ha, hb]; ac_rfl

private theorem combine (hp : Valid p) (hq : Valid q) (a : Cell) (r : Patch)
    (g : r.gates = p.gates ++ q.gates.map (shift a))
    (s : r.signals = p.signals ++ q.signals.map (shift a))
    (ha : a.1 % 6 = 0 ∧ a.2 % 6 = 0)
    (hb : ∀ x ∈ p.cells, ∀ y ∈ q.cells, x ≠ a + y) :
    r.cells.Nodup ∧ (∀ t ∈ r.gates, t.shape.arity ≠ 2 →
      t.cell.1 % 6 = 2 ∧ t.cell.2 % 6 = 2) ∧
    r.cells.Perm (p.cells ++ q.cells.map (a + ·)) := by
  have perm : r.cells.Perm (p.cells ++ q.cells.map (a + ·)) := by
    apply Multiset.coe_eq_coe.mp
    simp only [cells, g, s, List.map_append, List.map_map, ← Multiset.coe_add]
    change (_ + ↑(q.gates.map ((a + ·) ∘ Tile.cell)) + (_ +
      ↑(q.signals.map ((a + ·) ∘ Tile.cell))) : Multiset Cell) = _
    ac_rfl
  refine ⟨perm.nodup_iff.mpr (List.nodup_append.mpr
    ⟨hp.nodup, hq.nodup.map (add_right_injective a), ?_⟩), ?_, perm⟩
  · intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact hb _ hx _ hz
  · rw [g]
    intro t ht hn
    rcases List.mem_append.mp ht with ht | ht
    · exact hp.space t ht hn
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have ⟨hx, hy⟩ := hq.space u hu hn
    simp [shift, Int.add_emod, ha.1, ha.2, hx, hy]

/-- Placing two valid patches of equal height side by side preserves validity. -/
public theorem Valid.beside (hp : Valid p) (hq : Valid q) (h : p.h = q.h) :
    Valid (p.beside q) := by
  have dp := hp.dims
  have dq := hq.dims
  obtain ⟨hd, hs, hm⟩ := combine hp hq (p.w, 0) (p.beside q) rfl rfl ⟨dp.2.2.1, rfl⟩
    (by
      intro x hx y hy he
      have := hp.bounds _ hx
      have := hq.bounds _ hy
      have he' : x.1 = p.w + y.1 := congrArg Prod.fst he
      omega)
  refine ⟨by simp only [Patch.beside]; omega, ?_, hd, ?_, hs, ?_⟩
  · have hc := hp.cols
    have he := hq.cols
    simp only [List.forall_mem_append] at hc he
    simp only [Patch.beside, List.forall_mem_append, offset, List.forall_mem_map]
    exact ⟨⟨fun x hx => by have := hc.1 x hx; omega,
      fun x hx => by have := he.1 x hx; omega⟩,
      fun x hx => by have := hc.2 x hx; omega, fun x hx => by have := he.2 x hx; omega⟩
  · intro x hx
    rcases List.mem_append.mp (hm.mem_iff.mp hx) with hx | hx
    · have := hp.bounds x hx
      simp only [Patch.beside]
      omega
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hq.bounds y hy
    simp only [Patch.beside, Prod.fst_add, Prod.snd_add]
    omega
  · have he := add_balance hp hq (p.w, 0)
    apply Multiset.coe_eq_coe.mp
    simp only [Patch.beside, line, List.map_append, ← Multiset.coe_add, ← add_assoc,
      zero_add, h] at he ⊢
    exact he

/-- Stacking two valid patches of equal width preserves validity when the
output columns of the upper patch match the input columns of the lower one. -/
public theorem Valid.stack (hp : Valid p) (hq : Valid q) (w : p.w = q.w)
    (io : p.outs = q.ins) : Valid (p.stack q) := by
  have dp := hp.dims
  have dq := hq.dims
  obtain ⟨hd, hs, hm⟩ := combine hp hq (0, p.h) (p.stack q) rfl rfl ⟨rfl, dp.2.2.2⟩
    (by
      intro x hx y hy he
      have := hp.bounds _ hx
      have := hq.bounds _ hy
      have he' : x.2 = p.h + y.2 := congrArg Prod.snd he
      omega)
  refine ⟨by simp only [Patch.stack]; omega, ?_, hd, ?_, hs, ?_⟩
  · have hc := hp.cols
    have he := hq.cols
    simp only [Patch.stack, List.forall_mem_append, w] at hc he ⊢
    exact ⟨hc.1, he.2⟩
  · intro x hx
    rcases List.mem_append.mp (hm.mem_iff.mp hx) with hx | hx
    · have := hp.bounds x hx
      simp only [Patch.stack]
      omega
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hq.bounds y hy
    simp only [Patch.stack, Prod.fst_add, Prod.snd_add]
    omega
  · have he := add_balance hp hq (0, p.h)
    have ho (l : List ℤ) : offset 0 l = l := by simp [offset]
    simp only [ho, io] at he
    rw [add_right_comm] at he
    apply Multiset.coe_eq_coe.mp
    simp only [Patch.stack, ← Multiset.coe_add]
    exact add_right_cancel he

/-- In a valid patch, every gate arm reads an internal signal or a listed input. -/
public theorem Valid.source (hp : Valid p) {t : Tile} (ht : t ∈ p.gates) (i : t.shape.Arm) :
    t.read i ∈ p.signals.map Tile.cell ∨ ∃ x ∈ p.ins, (x, (-1 : ℤ)) = t.read i := by
  have hm := hp.balance.mem_iff.mp (List.mem_append_left _ ((pins_mem _ _ (t.pin false i)).mpr
    ⟨t, ht, i, rfl⟩))
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨s, hs, j, he⟩ := (pins_mem _ _ _).mp hm
    exact Or.inl (List.mem_map.mpr ⟨s, hs, congrArg Prod.fst he⟩)
  obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
  exact Or.inr ⟨x, hx, congrArg Prod.fst he⟩

private theorem isolated (hp : Valid p) (i j : Fin p.gates.length)
    (a : (p.gates.get i).shape.Arm) (b : (p.gates.get j).shape.Arm)
    (hi : (p.gates.get i).shape.arity ≠ 2) (hj : (p.gates.get j).shape.arity ≠ 2)
    (he : (p.gates.get i).read a = (p.gates.get j).read b) :
    (⟨i, a⟩ : Ports p.gates.get) = ⟨j, b⟩ := by
  have bound : ∀ d : Fin 4, -1 ≤ (step d).1 ∧ (step d).1 ≤ 1 ∧
      -1 ≤ (step d).2 ∧ (step d).2 ≤ 1 := by decide
  have eq : (p.gates.get i).cell = (p.gates.get j).cell := by
    have := hp.space _ (p.gates.get_mem i) hi
    have := hp.space _ (p.gates.get_mem j) hj
    have := bound ((p.gates.get i).shape.face (p.gates.get i).rot a)
    have := bound ((p.gates.get j).shape.face (p.gates.get j).rot b)
    simp only [Tile.read, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at he
    exact Prod.ext (by omega) (by omega)
  have hd := hp.nodup
  rw [cells, List.map_append, List.nodup_append] at hd
  have hij : i = j := Fin.ext ((hd.1.getElem_inj (hi := by simp) (hj := by simp)).mp
    (by simpa using eq))
  subst j
  have aux (m : Shape) : ∀ (d : Fin 4) (x y : m.Arm),
      step (m.face d x) = step (m.face d y) → x = y := by cases m <;> decide +kernel
  rw [aux _ (p.gates.get i).rot a b (add_left_cancel he)]

open BitstringEncoding

/-- In a valid patch with no exposed columns and at least one gate, suppose
every two-coloring constant on each gate is constant on the signals. Then
the cloud admits a tour exactly when the gates admit a satisfying assignment. -/
public theorem Valid.tour_iff (hp : Valid p) (hi : p.ins = []) (ho : p.outs = [])
    (hne : p.gates ≠ []) (hc : ∀ v : Cell → Bool,
      (∀ t ∈ p.gates, ∀ i j, v (t.read i) = v (t.read j)) →
      ∃ b, ∀ t ∈ p.signals, v t.cell = b) :
    rectilinearTravelingSalesmanDec (bitEncode (cloud (field p.gates p.signals))) = true ↔
      ∃ v, ∀ t ∈ p.gates, Tile.accepts t v := by
  classical
  apply Field.tour_iff _ _ hne hp.nodup
  · have hb := hp.balance
    simp only [hi, ho, line, List.map_nil, List.append_nil] at hb
    ext k
    rw [← pins_mem, ← pins_mem, hb.mem_iff]
  refine ⟨?_, isolated hp⟩
  intro v hv i j a b
  obtain ⟨c, hc⟩ := hc (fun x => decide (v x)) (by
    intro t ht x y
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ht
    exact decide_eq_decide.mpr (hv k x y))
  have aux (k : Fin p.gates.length) (x : (p.gates.get k).shape.Arm) :
      decide (v ((p.gates.get k).read x)) = c := by
    have hs := hp.source (p.gates.get_mem k) x
    rw [hi] at hs
    obtain ⟨t, ht, he⟩ := List.mem_map.mp (hs.resolve_right (by simp))
    rw [← he]
    exact hc _ ht
  exact decide_eq_decide.mp ((aux i a).trans (aux j b).symm)

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Patch
