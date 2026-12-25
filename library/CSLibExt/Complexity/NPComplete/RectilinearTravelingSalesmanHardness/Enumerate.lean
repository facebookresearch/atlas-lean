/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Draw

/-!
# Bounded ranges for the two passes over a circuit

Index each clause from zero. The outward layers move to the right with
increasing column index. A bank of straight wires separates the two
directions. On the way back, the number of wires to the right of the
active pair increases from zero. Adjacent clauses have a common stride
that includes the twelve rows of their check.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Emit

open Lanes Patch Cslib.Complexity.DenseSAT

@[expose] public section

/-- A sweep across `n` slots has two layers per slot and a turning row. -/
def depth (n : ℕ) := 852 * (2 * n + 1)

/-- Emit the literal layers with `j` lanes already visited. -/
def outward (b : Bool) (y j n : ℕ) (s : ℕ → Option Bool) :=
  (List.range n).flatMap fun i => active b (y + 852 * i) (j + i) (n - (i + 1)) (s i)

/-- Emit the interchange layers in the order that restores the variables. -/
def returning (b : Bool) (y j n : ℕ) :=
  (List.range n).flatMap fun i => active b (y + 852 * (n + 1 + i)) (j + (n - (i + 1))) i none

/-- One sweep with `j` wires before the accumulator, starting at row `y`. -/
def across (b : Bool) (y j n : ℕ) (s : ℕ → Option Bool) :=
  outward b y j n s ++ repeatLane b 0 (y + 852 * n) (j + n + 1) straight ++ returning b y j n

/-- All clause rows and their checks, beginning at `y`. Only the last
check terminates the wires. -/
def rows (b : Bool) (y n m : ℕ) (s : ℕ → ℕ → Option Bool) :=
  (List.range m).flatMap fun i =>
    let t := y + i * (depth n + 12)
    across b t 0 n (s i) ++
      if i + 1 = m then boundary b (t + depth n) n .check .stop
      else boundary b (t + depth n) n .reset .wire

/-- Emit the start and all the clauses for the given slot table. -/
def pass (b : Bool) (n m : ℕ) (s : ℕ → ℕ → Option Bool) :=
  boundary b 0 n .low .free ++ rows b 12 n m s

/-- The gate pass followed by the signal pass. -/
def points (n m : ℕ) (s : ℕ → ℕ → Option Bool) :=
  pass false n m s ++ pass true n m s

end

private theorem layer_height (j k : ℕ) (s : Option Bool) : (layer j k s).h = ↑(852 : ℕ) := by
  change (copies straight j).h = _
  rw [copies_height, straight_size.2.1]
  rfl

private theorem sweep_height (j : ℕ) (c : Clause) : (sweep j c).h = ↑(depth c.length) := by
  induction c generalizing j with
  | nil => rw [sweep, copies_height, straight_size.2.1]; rfl
  | cons s c ih =>
    simp only [sweep, stack, layer_height, ih, depth, List.length_cons]
    omega

private theorem outward_succ (b : Bool) (y j n : ℕ) (s : ℕ → Option Bool) :
    outward b y j (n + 1) s =
      active b y j n (s 0) ++ outward b (y + 852) (j + 1) n (fun i => s (i + 1)) := by
  unfold outward
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.add_sub_cancel]
  refine congrArg₂ List.append rfl ?_
  apply List.flatMap_congr
  intro i _
  rw [show y + 852 * i.succ = y + 852 + 852 * i by omega,
    show j + i.succ = j + 1 + i by omega,
    show n + 1 - (i.succ + 1) = n - (i + 1) by omega]

private theorem returning_succ (b : Bool) (y j n : ℕ) :
    returning b y j (n + 1) = returning b (y + 852) (j + 1) n ++
      active b (y + 852 + depth n) j n none := by
  unfold returning
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  refine congrArg₂ List.append ?_ ?_
  · apply List.flatMap_congr
    intro i hi
    have := List.mem_range.mp hi
    rw [show y + 852 * (n + 1 + 1 + i) = y + 852 + 852 * (n + 1 + i) by omega,
      show j + (n + 1 - (i + 1)) = j + 1 + (n - (i + 1)) by omega]
  · unfold depth
    rw [show y + 852 * (n + 1 + 1 + n) = y + 852 + 852 * (2 * n + 1) by omega,
      Nat.sub_self, Nat.add_zero j]

private theorem draw_sweep (b : Bool) (y j : ℕ) (c : Clause) (s : ℕ → Option Bool)
    (hs : ∀ i < c.length, s i = (c)[i]?.join) :
    draw b 0 y (sweep j c) = across b y j c.length s := by
  induction c generalizing y j s with
  | nil =>
    rw [sweep, repeated straight_size.1]
    simp [across, outward, returning]
  | cons a c ih =>
    rw [sweep, vertical (layer_height ..), draw_layer, vertical (sweep_height ..), draw_layer,
      ih (y + 852) (j + 1) (fun i => s (i + 1)) (fun i hi => hs (i + 1) (by simpa))]
    have hz : s 0 = a := hs 0 (by simp)
    simp only [across, List.length_cons, outward_succ, returning_succ, hz,
      show j + (c.length + 1) = j + 1 + c.length by omega,
      show y + 852 * (c.length + 1) = y + 852 + 852 * c.length by omega, List.append_assoc]

private theorem draw_visit (b : Bool) (y n : ℕ) (c : Clause) (s : ℕ → Option Bool)
    (hs : ∀ i < n, s i = (c)[i]?.join) :
    draw b 0 y (visit n c) = across b y 0 n s := by
  have he := draw_sweep b y 0 (slots n c) s (by
    rw [slots_length]
    intro i hi
    rw [slots, List.getElem?_map, List.getElem?_range hi]
    exact hs i hi)
  rw [slots_length] at he
  exact he

private theorem rows_cons (b : Bool) (y n m : ℕ) (s : ℕ → ℕ → Option Bool) :
    rows b y n (m + 2) s = across b y 0 n (s 0) ++
      (boundary b (y + depth n) n .reset .wire ++
        rows b (y + depth n + 12) n (m + 1) (fun i => s (i + 1))) := by
  unfold rows
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.succ.injEq,
    show ¬ 1 = m + 2 by omega, ↓reduceIte, List.append_assoc]
  refine congrArg₂ List.append rfl (congrArg₂ List.append rfl ?_)
  apply List.flatMap_congr
  intro i _
  rw [show y + i.succ * (depth n + 12) =
    y + depth n + 12 + i * (depth n + 12) by rw [Nat.succ_mul]; omega]

private theorem draw_body (b : Bool) (y n : ℕ) (c : Clause) (cs : CNF)
    (s : ℕ → ℕ → Option Bool)
    (hs : ∀ i < (c :: cs).length, ∀ j < n, s i j = ((c :: cs).getD i [])[j]?.join) :
    draw b 0 y (body n c cs) = rows b y n (c :: cs).length s := by
  have ht (d : Clause) : (visit n d).h = ↑(depth n) := by
    rw [visit, sweep_height, slots_length]
  induction cs generalizing c s y with
  | nil =>
    rw [body, vertical (ht _), draw_visit b y n c (s 0) (hs 0 (by simp)), finish,
      draw_ends b _ _ .check .stop rfl rfl]
    simp [rows, List.range_succ]
  | cons d ds ih =>
    rw [body, vertical (ht _), draw_visit b y n c (s 0) (hs 0 (by simp)),
      vertical (p := reset n) (h := 12) rfl,
      ih (y + depth n + 12) d (fun i => s (i + 1))
        (fun i hi => hs (i + 1) (Nat.succ_lt_succ hi)),
      reset, draw_ends b _ _ .reset .wire rfl rfl, List.length_cons, List.length_cons,
      List.length_cons, rows_cons b y n ds.length]

private theorem draw_pass (b : Bool) (n : ℕ) (c : Clause) (cs : CNF) (s : ℕ → ℕ → Option Bool)
    (hs : ∀ i < (c :: cs).length, ∀ j < n, s i j = ((c :: cs).getD i [])[j]?.join) :
    draw b 0 0 (circuit n c cs) = pass b n (c :: cs).length s := by
  rw [circuit, vertical (p := start n) (h := 12) rfl, start,
    draw_ends b _ _ .low .free rfl rfl, draw_body b _ n c cs s hs]
  rfl

/-- If the table agrees with every slot of a nonempty formula within
width `n`, reading missing slots as absent, the bounded loops emit the
exact field of the corresponding circuit, in order. -/
public theorem points_eq (n : ℕ) (c : Clause) (cs : CNF) (s : ℕ → ℕ → Option Bool)
    (hs : ∀ i < (c :: cs).length, ∀ j < n, s i j = ((c :: cs).getD i [])[j]?.join) :
    points n (c :: cs).length s =
      field (circuit n c cs).gates (circuit n c cs).signals := by
  rw [← origin, draw_pass false _ _ _ _ hs, draw_pass true _ _ _ _ hs]
  rfl

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Emit
