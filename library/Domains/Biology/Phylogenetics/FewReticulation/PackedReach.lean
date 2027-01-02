/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.FiniteMask

/-!
# Reachability between three reticulation components

A simple route on three components uses at most two edges. Testing the direct route and
the three possible intermediate components avoids re-expanding the transitive closure at
every unary-head test in the census.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation.NormalFast

open NormalForestCensus Relation

/-- Marks whose source is the given component. -/
def source (o : Owner 3) (s : Slot 3) := pack (fun a => o a == s)

/-- A source mask represents precisely the marks of that component. -/
theorem decode_source (o : Owner 3) (s : Slot 3) : decode (source o s) = assigned o s := by
  ext a
  simp [source, mem_decode, bit_pack, assigned]

/-- A jump out of component `i` enters reticulation component `j`. -/
def edge (o : Owner 3) (i j : Fin 3) := o (j, 0) == some i || o (j, 1) == some i

private theorem edge_spec {o : Owner 3} {i j : Fin 3} : edge o i j = true ↔
    ∃ s : Fin 2, o (j, s) = some i := by
  simp only [edge, Bool.or_eq_true, beq_iff_eq]
  exact ⟨fun h => h.elim (fun e => ⟨0, e⟩) (fun e => ⟨1, e⟩),
    fun ⟨s, e⟩ => by fin_cases s <;> simp_all⟩

/-- Reflexive reachability on the three numbered components. -/
def route (o : Owner 3) (i j : Fin 3) := i == j || edge o i j ||
  (edge o i 0 && edge o 0 j) || (edge o i 1 && edge o 1 j) || (edge o i 2 && edge o 2 j)

private theorem route_spec {o : Owner 3} {i j : Fin 3} : route o i j = true ↔
    i = j ∨ edge o i j = true ∨ ∃ l, edge o i l = true ∧ edge o l j = true := by
  simp only [route, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ((((eq | e) | h) | h) | h)
    · exact .inl eq
    · exact .inr (.inl e)
    · exact .inr (.inr ⟨0, h⟩)
    · exact .inr (.inr ⟨1, h⟩)
    · exact .inr (.inr ⟨2, h⟩)
  · rintro (eq | e | ⟨l, h⟩)
    · tauto
    · tauto
    · fin_cases l <;> tauto

private theorem route_step {o : Owner 3} {i j k : Fin 3} (r : route o i j = true)
    (e : edge o j k = true) : route o i k = true := by
  apply route_spec.mpr
  rcases route_spec.mp r with rfl | h | ⟨l, hit, htj⟩
  · exact .inr (.inl e)
  · exact .inr (.inr ⟨j, h, e⟩)
  · by_cases rep : i = k
    · exact .inl rep
    by_cases il : i = l
    · exact .inr (.inr ⟨j, il ▸ htj, e⟩)
    by_cases ij : i = j
    · exact .inr (.inl (ij ▸ e))
    by_cases lk : l = k
    · exact .inr (.inl (lk ▸ hit))
    by_cases jk : j = k
    · exact .inr (.inr ⟨l, hit, jk ▸ htj⟩)
    by_cases lj : l = j
    · exact .inr (.inr ⟨j, lj ▸ hit, e⟩)
    omega

/-- After jumping into reticulation `i`, can one reach an ordinary vertex in this slot? -/
def lands (o : Owner 3) (i : Fin 3) : Slot 3 → Bool
  | none => false
  | some j => route o i j

private theorem row_spec {o : Owner 3} {a b : Mark 3} :
    b ∈ NormalReach.row (dep o) a ↔ lands o a.1 (o b) = true := by
  rw [NormalReach.mem_row]
  constructor
  · intro path
    induction path with
    | single e =>
      rw [show o _ = some a.1 from of_decide_eq_true e]
      exact route_spec.mpr (.inl rfl)
    | @tail c d _ e ih =>
      rw [show o d = some c.1 from of_decide_eq_true e]
      cases hc : o c with
      | none => rw [hc] at ih; contradiction
      | some j =>
        rw [hc] at ih
        exact route_step ih (edge_spec.mpr ⟨c.2, hc⟩)
  · cases hb : o b with
    | none => intro h; contradiction
    | some j =>
      intro r
      rcases route_spec.mp r with h | h | ⟨l, h, g⟩
      · exact .single (by simp [dep, hb, h])
      · obtain ⟨s, hs⟩ := edge_spec.mp h
        exact (TransGen.single (r := fun u v => dep o u v = true)
          (show dep o a (j, s) = true by simp [dep, hs])).tail
          (by simp [dep, hb])
      · obtain ⟨s, hs⟩ := edge_spec.mp h
        obtain ⟨t, ht⟩ := edge_spec.mp g
        exact ((TransGen.single (r := fun u v => dep o u v = true)
          (show dep o a (l, s) = true by simp [dep, hs])).tail
          (show dep o (l, s) (j, t) = true by simp [dep, ht])).tail (by simp [dep, hb])

/-- Reject cycles and forbidden jumps directly on the incidence data. -/
def valid (o : Owner 3) := allMarks.all fun a => !(lands o a.1 (o a) || lands o a.1 (o (twin a)))

/-- The closed-form route tests have the same truth value as the finite-set definition. -/
theorem valid_spec (o : Owner 3) : valid o = coherent o := by
  apply Bool.eq_iff_iff.mpr
  simp only [valid, List.all_eq_true, coherent, decide_eq_true_eq, row_spec, Bool.not_eq_true,
    Bool.not_eq_true', Bool.or_eq_false_iff]
  have mem : ∀ a : Mark 3, a ∈ allMarks := by decide +kernel
  grind

/-- The forbidden descendants of a proposed unary head. -/
def banned (o : Owner 3) (a : Mark 3) :=
  pack (fun j => j == twin a || lands o j.1 (o (twin a)))

/-- Packed ancestor exclusions agree with all restricted and unrestricted paths. -/
theorem banned_spec (o : Owner 3) (a j : Mark 3) : bit (banned o a) j = forbidden o a j := by
  rw [banned, bit_pack]
  apply Bool.eq_iff_iff.mpr
  simp only [forbidden, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, row_spec]

end Domains.Biology.Phylogenetics.FewReticulation.NormalFast
