/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Strip
public import CSLibExt.Computability.Complexity.DenseSAT

/-!
# A sweep across one dense clause

Pass an accumulator to the right across the assignment, updating it with
the literal at each position. Leave one row of wires at the turning point
and restore the assignment by interchanging the accumulator with each
variable in reverse order. All inputs are connected to the accumulator.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Lanes

open Patch Cslib.Complexity.DenseSAT

@[expose] public section

/-- Sweep across a clause, leaving the first `j` lanes untouched. -/
def sweep (j : ℕ) : Clause → Patch
  | [] => copies straight (j + 1)
  | s :: c => (layer j c.length s).stack
      ((sweep (j + 1) c).stack (layer j c.length none))

/-- The final value of the accumulator after visiting the given slots. -/
def scan (m : Mode) : Clause → Bool → List Bool → Bool
  | s :: c, a, b :: v => scan m c (feed m s a b) v
  | _, a, _ => a

end

/-- A sweep is a regular strip, including the untouched prefix and the
accumulator among the lanes. -/
public theorem sweep_regular (j : ℕ) (c : Clause) :
    Regular (sweep j c) (j + c.length + 1) := by
  induction c generalizing j with
  | nil => exact bank _
  | cons s c ih =>
    have hm : Regular (sweep (j + 1) c) (j + c.length + 2) := by
      rw [show j + c.length + 2 = j + 1 + c.length + 1 by omega]
      exact ih _
    rw [sweep, List.length_cons, ← Nat.add_assoc]
    exact (layer_regular ..).stack (hm.stack (layer_regular ..))

variable {j k : ℕ} {m : Mode} {x y u v : List Bool} {c : Clause}

private theorem layer_at (s : Option Bool) (a b : Bool) (hu : u.length = j) (hv : v.length = k) :
    (layer j k s).Rel m (u ++ a :: b :: v) y ↔
      y = u ++ b :: feed m s a b :: v ∧ (m = .link → a = b) := by
  rw [layer_rel]
  constructor
  · rintro ⟨u', v', a', b', hu', _, he, hy, hab⟩
    obtain ⟨rfl, h⟩ := List.append_inj he (hu.trans hu'.symm)
    obtain ⟨rfl, h'⟩ := List.cons.inj h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h'
    exact ⟨hy, hab⟩
  · rintro ⟨rfl, he⟩
    exact ⟨u, v, a, b, hu, hv, rfl, rfl, he⟩

private theorem scan_link (c : Clause) (a : Bool) (v : List Bool) : scan .link c a v = a := by
  induction c generalizing v with
  | nil => rfl
  | cons s c ih => cases v <;> simp [scan, ih, feed]

private theorem sweep_at (hu : u.length = j) (hv : v.length = c.length) (a : Bool) :
    (sweep j c).Rel m (u ++ a :: v) y ↔
      y = u ++ scan m c a v :: v ∧ (m = .link → ∀ b ∈ v, b = a) := by
  induction c generalizing u j v a y with
  | nil =>
    obtain rfl : v = [] := by simpa using hv
    rw [sweep, bank_rel]
    simp [scan, hu]
  | cons s c ih =>
    obtain ⟨b, v, rfl, hlen⟩ := List.length_eq_succ_iff.mp hv
    have h : Regular (sweep (j + 1) c) (j + c.length + 2) := by
      rw [show j + c.length + 2 = j + 1 + c.length + 1 by omega]
      exact sweep_regular _ _
    have hp := layer_regular j c.length s
    have hq := layer_regular j c.length none
    have hi {y : List Bool} := ih (y := y) (u := u ++ [b]) (j := j + 1)
      (by simp [hu]) hlen (feed m s a b)
    have he (d : Bool) : feed m none b d = b := by cases m <;> simp [feed, hit]
    rw [sweep, hp.rel (h.stack hq)]
    simp only [layer_at s a b hu hlen, h.rel hq]
    simp only [List.append_assoc, List.singleton_append] at hi
    constructor
    · rintro ⟨_, ⟨rfl, hab⟩, z, hz, hy⟩
      obtain ⟨rfl, hc⟩ := hi.mp hz
      have hf := ((layer_at none b _ hu hlen).mp hy).1
      rw [he] at hf
      refine ⟨hf, ?_⟩
      rintro rfl
      rw [List.forall_mem_cons]
      exact ⟨(hab rfl).symm, hc rfl⟩
    · rintro ⟨rfl, hc⟩
      refine ⟨_, ⟨rfl, fun hm => (hc hm _ (List.mem_cons_self ..)).symm⟩, _,
        hi.mpr ⟨rfl, ?_⟩, (layer_at none b _ hu hlen).mpr ⟨?_, ?_⟩⟩
      · rintro rfl d hd
        exact hc rfl d (List.mem_cons_of_mem b hd)
      · rw [he]; rfl
      · rintro rfl
        rw [scan_link]
        exact hc rfl _ (List.mem_cons_self ..)

private theorem clause_cons (s : Option Bool) (b : Bool) :
    clauseSat (s :: c) (b :: v) ↔ hit s b = true ∨ clauseSat c v := by
  simp only [hit, beq_iff_eq]
  constructor
  · rintro ⟨_ | i, d, hd, he⟩
    · obtain rfl := Option.some.inj he
      exact Or.inl (Option.some.inj hd)
    · exact Or.inr ⟨i, d, hd, he⟩
  · rintro (rfl | ⟨i, d, hd, he⟩)
    · exact ⟨0, b, rfl, rfl⟩
    · exact ⟨i + 1, d, hd, he⟩

/-- With one assignment bit per slot, the accumulator finishes true
precisely when it began true or the clause is satisfied. -/
public theorem scan_logic (h : v.length = c.length) (a : Bool) :
    scan .logic c a v = true ↔ a = true ∨ clauseSat c v := by
  induction c generalizing a v with
  | nil => simp [scan, clauseSat_nil]
  | cons s c ih =>
    obtain ⟨b, v, rfl, hv⟩ := List.length_eq_succ_iff.mp h
    rw [scan, ih hv, clause_cons]
    simp [feed, or_assoc]

/-- On an input of the right size the sweep restores every variable and
returns the final accumulator at the left. In link mode all initial
variables must have the color of the accumulator. -/
public theorem sweep_rel :
    (sweep 0 c).Rel m x y ↔ ∃ a v, v.length = c.length ∧ x = a :: v ∧
      y = scan m c a v :: v ∧ (m = .link → ∀ b ∈ v, b = a) := by
  constructor
  · intro h
    have hx := h.lengths.1
    rw [(sweep_regular 0 c).top] at hx
    simp only [columns, ↓reduceIte, List.length_map, List.length_range, zero_add] at hx
    obtain ⟨a, v, rfl, hv⟩ := List.length_eq_succ_iff.mp hx
    exact ⟨a, v, hv, rfl, (sweep_at (u := []) rfl hv a).mp h⟩
  · rintro ⟨a, v, hv, rfl, h⟩
    exact (sweep_at (u := []) rfl hv a).mpr h

/-- With one assignment bit per slot, a full sweep from false to true
accepts exactly the satisfying assignments and transmits them unchanged. -/
public theorem sweep_logic (h : v.length = c.length) :
    (sweep 0 c).Rel .logic (false :: v) (true :: u) ↔ u = v ∧ clauseSat c v := by
  change (sweep 0 c).Rel .logic ([] ++ false :: v) (true :: u) ↔ _
  rw [sweep_at (u := []) (j := 0) rfl h]
  simp [eq_comm (a := true), scan_logic h, and_comm]

/-- Every link trace through a full sweep is constant on its inputs. -/
public theorem sweep_link (h : (sweep 0 c).Rel .link x y) : ∃ a, ∀ b ∈ x, b = a := by
  obtain ⟨a, v, _, rfl, _, hc⟩ := sweep_rel.mp h
  exact ⟨a, List.forall_mem_cons.mpr ⟨rfl, hc rfl⟩⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Lanes
