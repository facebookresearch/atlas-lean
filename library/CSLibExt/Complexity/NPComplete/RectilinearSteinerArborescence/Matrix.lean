/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Sweep
public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
public import CSLibExt.Computability.Complexity.DenseSATInNP
public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Flags
public import CSLibExt.Complexity.NPComplete.CubicTile.LogicCell

/-!
# Dense clauses as incidence tables

Use the padded representation of dense SAT with unary width and height and two literal
flags per position. An empty encoding of the padded table yields no clauses and no
variables. This includes bit strings whose dense decoding has no completed clause.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Logic

open Cslib.Complexity.DenseSAT
open RectilinearTravelingSalesman.Emit (header header_eq)
open CubicTile (flags)
open DominatingSetPartialGrid.PadDense DominatingSetPartialGrid.Construction

/-- Read `m` rows of `n` pairs of occurrence flags from the payload, defaulting missing bits to
false. -/
def incidence (n m : ℕ) (bs : Word) : Table :=
  (List.range m).map fun i => (List.range n).map (flags n bs i)

/-- Read the unary column and row counts, then the occurrence pairs from the remaining bits. -/
def matrix (v : Word) : Table :=
  incidence (header true v).length (header true (header false v)).length
    (header false (header false v))

/-- Construct the clause sheet using the first unary header for its variable count and the
decoded incidence table for its rows. -/
def render (T : Blocks) (v : Word) := sheet T (header true v).length (matrix v)

/-- With correct blocks, every rendered row has seven columns per variable in the first unary
header plus seven accumulator columns. -/
theorem render_width {T : Blocks} (h : Correct T) (v : Word) :
    Rect (width (header true v).length) (render T v) := by
  apply sheet_width h
  intro fs hf
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
  rw [List.length_map, List.length_range]

/-- For an in-range slot of a width-bounded dense formula, the two lookups in
`DominatingSetPartialGrid.Construction.getD_paddedBits` give its literal test. -/
private theorem update_flags_iff {φ : CNF} {n i j : ℕ} (hφ : ∀ c ∈ φ, c.length ≤ n)
    (hi : i < φ.length) (hj : j < n) (x : Bool) :
    update (flags n (paddedBits n φ) i j) false x = true ↔ φ[i][j]? = some (some x) := by
  have hp := getD_paddedBits hφ hi (k := 2 * j) (by omega)
  have hn := getD_paddedBits hφ hi (k := 2 * j + 1) (by omega)
  rw [show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega] at hp
  rw [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega] at hn
  have truth : ∀ (p q : Bool) (v : Option (Option Bool)) (y : Bool),
      (p = true ↔ v = some (some true)) → (q = true ↔ v = some (some false)) →
      (update (p, q) false y = true ↔ v = some (some y)) := by
    intro p q v y
    rcases v with _ | (_ | (_ | _)) <;> cases p <;> cases q <;> cases y <;> decide
  exact truth _ _ _ x hp hn

private theorem hit_iff {φ : CNF} {n i : ℕ} (hφ : ∀ c ∈ φ, c.length ≤ n)
    (hi : i < φ.length) (x : Word) (hx : x.length = n) :
    hit ((List.range n).map (flags n (paddedBits n φ) i)) x = true ↔ clauseSat φ[i] x := by
  rw [hit, List.any_eq_true]
  constructor
  · rintro ⟨z, hz, hu⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
    have hlt : j < n := by
      simpa only [List.length_zip, List.length_map, List.length_range, hx, min_self] using hj
    rw [List.getElem_zip, List.getElem_map, List.getElem_range] at hu
    exact ⟨j, x[j]'(by omega), (update_flags_iff hφ hi hlt _).mp hu,
      List.getElem?_eq_getElem (by omega)⟩
  · rintro ⟨j, b, hc, hb⟩
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
    have hlt : j < ((List.range n).map (flags n (paddedBits n φ) i) |>.zip x).length := by
      simpa only [List.length_zip, List.length_map, List.length_range, ← hx, min_self] using hj
    refine ⟨_, List.getElem_mem hlt, ?_⟩
    rw [List.getElem_zip, List.getElem_map, List.getElem_range]
    exact (update_flags_iff hφ hi (by omega : j < n) _).mpr hc

private theorem table_iff {φ : CNF} {n : ℕ} (hφ : ∀ c ∈ φ, c.length ≤ n) :
    (∃ x : Word, x.length = n ∧ ∀ fs ∈ incidence n φ.length (paddedBits n φ), hit fs x = true) ↔
      ∃ x, cnfSat φ x := by
  constructor
  · rintro ⟨x, hx, hall⟩
    refine ⟨x, fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    exact (hit_iff hφ hi x hx).mp (hall _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  · rintro ⟨x, hs⟩
    let y := (List.range n).map fun j => x.getD j false
    have hy : y.length = n := by simp [y]
    refine ⟨y, hy, fun fs hf => ?_⟩
    obtain ⟨i, him, rfl⟩ := List.mem_map.mp hf
    have hi := List.mem_range.mp him
    apply (hit_iff hφ hi y hy).mpr
    obtain ⟨j, b, h₁, h₂⟩ := hs _ (List.getElem_mem hi)
    obtain ⟨hj, hbj⟩ := List.getElem?_eq_some_iff.mp h₂
    have hlen := hφ _ (List.getElem_mem hi)
    have hlt : j < n := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h₁).choose hlen
    refine ⟨j, b, h₁, ?_⟩
    rw [List.getElem?_eq_getElem (by omega : j < y.length)]
    simp only [y, List.getElem_map, List.getElem_range, List.getD_eq_getElem x false hj, hbj]

/-- For correct blocks, dense SAT accepts `w` exactly when the sheet rendered from `padDense w`
accepts at the width determined by its first unary header. -/
theorem render_correct {T : Blocks} (h : Correct T) (w : Word) :
    denseSatDec w = true ↔
      Accepts (width (header true (padDense w)).length) (render T (padDense w)) := by
  classical
  have hm (v : Word) : ∀ fs ∈ matrix v, fs.length = (header true v).length := by
    intro fs hf
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
    rw [List.length_map, List.length_range]
  rw [denseSatDec, decide_eq_true_eq, SAT, render, sheet_iff h _ _ (hm _)]
  by_cases he : decodeCNF w = []
  · have hv : padDense w = [] := by simp [padDense, he]
    rw [hv, he]
    exact ⟨fun _ => ⟨[], rfl, fun _ h => by contradiction⟩,
      fun _ => ⟨[], fun _ h => by contradiction⟩⟩
  · have hv : padDense w = List.replicate (w.length / 2) true ++ false ::
        (List.replicate (decodeCNF w).length true ++
          false :: paddedBits (w.length / 2) (decodeCNF w)) := by simp [padDense, he]
    rw [matrix, hv, (header_eq _ _).1, (header_eq _ _).2, (header_eq _ _).1, (header_eq _ _).2,
      List.length_replicate, List.length_replicate]
    exact (table_iff (decodeCNF_clause_length_le w)).symm

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Logic
