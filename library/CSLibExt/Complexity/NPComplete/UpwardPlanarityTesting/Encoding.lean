/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Mesh
public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTestingDefs

/-!
# Numbering the mesh

Allocate a block of seventeen consecutive positions per lattice point. Unused slots
have no arcs. A triangular extension only has to represent the sites used by arcs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid

/-- Number a site by its row-major lattice index and the slot within its block. -/
def number (n : ℕ) (a : Site) : ℕ := (a.2.1 * (n + 1) + a.1) * 17 + a.2.2

/-- The instance has a block of seventeen vertices at each lattice point. Its arcs
are the numbered mesh arcs. -/
def emit (d : Grid) : UpwardPlanarityTestingInstance :=
  let n := d.1.length
  ((n + 1) * (n + 1) * 17, (mesh d).map fun e => (number n e.1, number n e.2))

variable {n : ℕ} {u v : Site} {d : Grid}

/-- Row-major numbering with seventeen slots is injective on the allocated range. -/
theorem number_inj (h : Fits n u) (k : Fits n v) (e : number n u = number n v) : u = v := by
  unfold Fits at h k
  unfold number at e
  have eq : u.2.1 * (n + 1) + u.1 = v.2.1 * (n + 1) + v.1 := by omega
  rw [Nat.mul_comm u.2.1, Nat.mul_comm v.2.1] at eq
  have a := congrArg (· / (n + 1)) eq
  simp only [Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (Nat.lt_succ_of_le h.1),
    Nat.div_eq_of_lt (Nat.lt_succ_of_le k.1), Nat.add_zero] at a
  rw [a] at eq
  exact Prod.ext (by omega) (Prod.ext a (by omega))

/-- A site in range gets a number strictly below the allocation. -/
theorem number_lt (h : Fits n u) : number n u < (n + 1) * (n + 1) * 17 := by
  have e := Nat.mul_le_mul_right (n + 1) h.2.1
  unfold Fits at h
  unfold number
  rw [Nat.succ_mul]
  omega

/-- Every arc of the emitted instance comes from a named mesh arc and conversely. -/
theorem mem_emit {a b : ℕ} : (a, b) ∈ (emit d).2 ↔ ∃ u v, (u, v) ∈ mesh d ∧
    number d.1.length u = a ∧ number d.1.length v = b := by
  simp [emit, List.mem_map]

/-- The numbered mesh contains no repeated arcs and every endpoint is in range. -/
theorem valid_arcs (d : Grid) : (emit d).2.Nodup ∧
    ∀ e ∈ (emit d).2, e.1 < (emit d).1 ∧ e.2 < (emit d).1 := by
  constructor
  · apply (List.nodup_map_iff_inj_on (mesh_nodup d)).mpr
    rintro ⟨a, b⟩ h ⟨c, e⟩ k eq
    obtain ⟨ha, hb⟩ := fits_mesh h
    obtain ⟨hc, he⟩ := fits_mesh k
    exact Prod.ext (number_inj ha hc (Prod.mk.inj eq).1) (number_inj hb he (Prod.mk.inj eq).2)
  · rintro ⟨a, b⟩ h
    obtain ⟨u, v, uv, rfl, rfl⟩ := mem_emit.mp h
    exact ⟨number_lt (fits_mesh uv).1, number_lt (fits_mesh uv).2⟩

/-- Feasibility of the numbered mesh implies well-formedness, since heights exclude
all directed cycles. -/
theorem wellFormed (h : UpwardPlanarityTestingFeasible (emit d)) : WellFormed (emit d) := by
  obtain ⟨f, _, rise, _⟩ := h
  refine ⟨(valid_arcs d).1, (valid_arcs d).2, fun x hx => ?_⟩
  have lt {a b} (p : Relation.TransGen (Graph (emit d)).Adj a b) : (f a).2 < (f b).2 := by
    induction p with
    | single e => exact rise e
    | tail _ e ih => exact ih.trans (rise e)
  exact (lt hx).false

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid
