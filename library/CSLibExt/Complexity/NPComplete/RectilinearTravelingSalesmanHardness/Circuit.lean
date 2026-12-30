/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Ends
public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Sweep

/-!
# A closed circuit for a nonempty dense formula

The assignment has one lane for each slot of a padded clause. Each clause
uses one sweep and a true check. At reset the two parts of the accumulator
do not touch, but a variable lane joins the two adjacent sweeps. This uses
the positive width of the assignment.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Lanes

open Patch BitstringEncoding Cslib.Complexity.DenseSAT

@[expose] public section

/-- Read the first `n` slots, filling missing slots with empty ones. -/
def slots (n : ℕ) (c : Clause) : Clause :=
  (List.range n).map fun i => (c)[i]?.join

/-- A sweep for one clause on an assignment of width `n`. -/
def visit (n : ℕ) (c : Clause) := sweep 0 (slots n c)

/-- Place one sweep per clause and a check at its foot. A nonfinal
check also supplies the false accumulator for the next clause. -/
def body (n : ℕ) (c : Clause) : CNF → Patch
  | [] => (visit n c).stack (finish n)
  | d :: ds => (visit n c).stack ((reset n).stack (body n d ds))

/-- The closed rectangle of a nonempty formula. -/
def circuit (n : ℕ) (c : Clause) (cs : CNF) := (start n).stack (body n c cs)

end

variable {p q : Patch} {n : ℕ} {c : Clause} {cs : CNF} {v x : List Bool} {m : Mode}

/-- There is a slot for each assignment lane. -/
public theorem slots_length (n : ℕ) (c : Clause) : (slots n c).length = n := by
  simp [slots]

private theorem slots_sat (hv : v.length = n) :
    clauseSat (slots n c) v ↔ clauseSat c v := by
  have e (i : ℕ) (b : Bool) (h : v[i]? = some b) :
      (slots n c)[i]? = some (some b) ↔ (c)[i]? = some (some b) := by
    have hi := (List.getElem?_eq_some_iff.mp h).choose
    rw [hv] at hi
    rw [slots, List.getElem?_map, List.getElem?_range hi]
    simp [Option.join_eq_some_iff]
  exact ⟨fun ⟨i, b, h, h'⟩ => ⟨i, b, (e i b h').mp h, h'⟩,
    fun ⟨i, b, h, h'⟩ => ⟨i, b, (e i b h').mpr h, h'⟩⟩

private theorem visit_regular (n : ℕ) (c : Clause) : Regular (visit n c) (n + 1) := by
  simpa only [visit, slots_length, zero_add] using sweep_regular 0 (slots n c)

private theorem visit_logic {u : List Bool} (hv : v.length = n) :
    (visit n c).Rel .logic (false :: v) (true :: u) ↔ u = v ∧ clauseSat c v := by
  rw [visit, sweep_logic (hv.trans (slots_length _ _).symm), slots_sat hv]

private structure Connected (p : Patch) (n : ℕ) : Prop extends Fits p (n + 1) true false where
  mono : ∀ {x}, p.Rel .link x [] → ∃ a, ∀ b ∈ x, b = a

private theorem prepend (hp : Fits p (n + 1) true false) (c : Clause) :
    Connected ((visit n c).stack p) n := by
  have hq := visit_regular n c
  have hw := hq.wide.trans hp.wide.symm
  have hi := hq.bottom.trans hp.top.symm
  have hc := hq.toCovered.stack hp.toCovered hw hi
    (fun ha _ _ hx _ => (hq.same ha).symm ▸ hx)
  refine ⟨⟨hc, hq.wide, hq.top, hp.bottom⟩, ?_⟩
  intro x h
  obtain ⟨_, h, _⟩ := (rel_stack hq.toValid hp.toValid hi).mp h
  exact sweep_link h

private theorem restart (hn : 0 < n) (hp : Connected p n) :
    Fits ((reset n).stack p) (n + 1) true false := by
  have hr := reset_fits n
  refine ⟨hr.toCovered.stack hp.toCovered (hr.wide.trans hp.wide.symm)
    (hr.bottom.trans hp.top.symm) ?_, hr.wide, hr.top, hp.bottom⟩
  intro x y z hxy hyz b hx _
  have hz : z = [] := List.length_eq_zero_iff.mp (hyz.lengths.2.trans (by rw [hp.bottom]; rfl))
  subst z
  obtain ⟨a, d, v, hv, rfl, rfl⟩ := reset_link hxy
  obtain ⟨u, hu⟩ := List.exists_mem_of_length_pos (hv.symm ▸ hn)
  obtain ⟨e, he⟩ := hp.mono hyz
  rw [← hx u (List.mem_cons_of_mem _ hu), he u (List.mem_cons_of_mem _ hu)]
  exact he

private theorem connected (hn : 0 < n) (c : Clause) (cs : CNF) :
    Connected (body n c cs) n := by
  induction cs generalizing c with
  | nil => exact prepend (finish_fits n) c
  | cons d ds ih => exact prepend (restart hn (ih d)) c

private theorem compose (hp : Fits p (n + 1) true true) (hq : Fits q (n + 1) true false) :
    (p.stack q).Rel m x [] ↔ ∃ y, p.Rel m x y ∧ q.Rel m y [] :=
  rel_stack hp.toValid hq.toValid (hp.bottom.trans hq.top.symm)

private theorem body_logic (hn : 0 < n) (hv : v.length = n) :
    (body n c cs).Rel .logic (false :: v) [] ↔ cnfSat (c :: cs) v := by
  induction cs generalizing c with
  | nil =>
    rw [body, compose (visit_regular n c).toFits (finish_fits n)]
    constructor
    · rintro ⟨_, h, hf⟩
      obtain ⟨w, _, rfl⟩ := finish_rel.mp hf
      exact List.forall_mem_singleton.mpr ((visit_logic hv).mp h).2
    · intro h
      exact ⟨_, (visit_logic hv).mpr ⟨rfl, h c (List.mem_cons_self ..)⟩,
        finish_rel.mpr ⟨v, hv, rfl⟩⟩
  | cons d ds ih =>
    have hd := connected hn d ds
    rw [body, compose (visit_regular n c).toFits (restart hn hd)]
    simp only [compose (reset_fits n) hd.toFits, cnfSat, List.forall_mem_cons]
    constructor
    · rintro ⟨_, h, _, hr, ht⟩
      obtain ⟨w, _, rfl, rfl⟩ := reset_rel.mp hr
      obtain ⟨rfl, hc⟩ := (visit_logic hv).mp h
      exact ⟨hc, List.forall_mem_cons.mp ((ih (c := d)).mp ht)⟩
    · rintro ⟨hc, ht⟩
      exact ⟨_, (visit_logic hv).mpr ⟨rfl, hc⟩, _, reset_rel.mpr ⟨v, hv, rfl, rfl⟩,
        (ih (c := d)).mpr (List.forall_mem_cons.mpr ht)⟩

/-- For positive assignment width and a nonempty formula, the closed
circuit encodes a tour exactly when a word of that width satisfies
all clauses. Missing slots contribute no literals. -/
public theorem circuit_iff (hn : 0 < n) (c : Clause) (cs : CNF) :
    let p := circuit n c cs
    rectilinearTravelingSalesmanDec (bitEncode (cloud (field p.gates p.signals))) = true ↔
      ∃ v : List Bool, v.length = n ∧ cnfSat (c :: cs) v := by
  have ha := start_fits n
  have hb := connected hn c cs
  have hg : (circuit n c cs).gates ≠ [] := by
    change (_ :: _) ≠ []
    exact List.cons_ne_nil _ _
  dsimp only
  rw [circuit, close ha.toCovered hb.toCovered (ha.wide.trans hb.wide.symm)
    (ha.bottom.trans hb.top.symm) ha.top hb.bottom hg (fun _ _ h => hb.mono h)]
  constructor
  · rintro ⟨_, hs, ht⟩
    obtain ⟨v, hv, rfl⟩ := start_rel.mp hs
    exact ⟨v, hv, (body_logic hn hv).mp ht⟩
  · rintro ⟨v, hv, ht⟩
    exact ⟨_, start_rel.mpr ⟨v, hv, rfl⟩, (body_logic hn hv).mpr ht⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Lanes
