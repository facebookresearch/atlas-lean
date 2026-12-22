/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.OneInThreeSatDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.List.Enum
import Mathlib.Data.List.GetD

/-!
# 3SAT reduces to 1-IN-3-SAT

First reduce 3SAT to SAT by NP membership and the Cook–Levin theorem. As in
`CSLibExt.Complexity.NPComplete.ListColoringHardness`, use the SAT reduction `reduceCol`
and the graph transducer `convF` to get canonical encodings of loop-free graphs on every input.
The resulting graphs are 3-colorable exactly on yes-instances.

Give each vertex a row of three variables, one per color. For each edge, require exactly one
true entry in each endpoint row. Add a fresh row for the edge, then require exactly one true
entry in each column of the three rows. This forbids equal colors, and distinct colors extend
by marking the missing color in the edge row. Repeating the endpoint constraints lets us visit
only the edge list, never enumerating a binary vertex count. Isolated vertices can take any color.
-/

namespace MetaMathlibExt.Complexity.NPComplete.OneInThreeSat

open BitstringEncoding Cslib.Logic.LegacyPL Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open GraphColoring (GraphColoringInstance)
open GraphColoring.Hardness GraphColoring.Transducer

private def triple (x y z : ℕ) : CNFClause := [(x, true), (y, true), (z, true)]

private def block (u v t : ℕ) : CNF :=
  triple (3 * u) (3 * u + 1) (3 * u + 2) ::
  triple (3 * v) (3 * v + 1) (3 * v + 2) ::
  (List.range 3).map fun j => triple (3 * u + j) (3 * v + j) (3 * t + j)

private def translate (g : GraphColoringInstance) : OneInThreeSatInstance :=
  (3 * (g.1 + g.2.1.length), g.2.1.zipIdx.flatMap fun p => block p.1.1 p.1.2 (g.1 + p.2))

private theorem wellFormed_translate {g : GraphColoringInstance} (hg : GraphColoring.WellFormed g) :
    WellFormed (translate g) := by
  unfold WellFormed translate
  rw [List.forall_mem_flatMap, List.forall_mem_zipIdx']
  intro i hi
  obtain ⟨hu, hv, -⟩ := hg.2 _ (List.getElem_mem hi)
  simp [block, triple]
  grind

-- The position-based condition from `OneInThreeSatFeasible`.
private def Hit (a : ℕ → Bool) (c : CNFClause) : Prop :=
  ∃ k < c.length, CNFLiteral.Satisfies a (c.getD k (0, false)) ∧
    ∀ j < c.length, CNFLiteral.Satisfies a (c.getD j (0, false)) → j = k

private def OneTrue (x y z : Bool) : Prop :=
  (x = true ∧ y = false ∧ z = false) ∨ (x = false ∧ y = true ∧ z = false) ∨
    (x = false ∧ y = false ∧ z = true)

private theorem hit_triple (a : ℕ → Bool) (x y z : ℕ) :
    Hit a (triple x y z) ↔ OneTrue (a x) (a y) (a z) := by
  simp only [Hit, triple, List.length_cons, List.length_nil, Nat.exists_lt_succ_left,
    Nat.forall_lt_succ_left, List.getD_cons_zero, List.getD_cons_succ, CNFLiteral.Satisfies]
  cases a x <;> cases a y <;> cases a z <;> simp [OneTrue]

private theorem hit_block (a : ℕ → Bool) (u v t : ℕ) :
    (∀ c ∈ block u v t, Hit a c) ↔
      OneTrue (a (3 * u)) (a (3 * u + 1)) (a (3 * u + 2)) ∧
      OneTrue (a (3 * v)) (a (3 * v + 1)) (a (3 * v + 2)) ∧
      ∀ j < 3, OneTrue (a (3 * u + j)) (a (3 * v + j)) (a (3 * t + j)) := by
  simp [block, hit_triple]

private def pick (a : ℕ → Bool) (u : ℕ) : Fin 3 :=
  if a (3 * u) then 0 else if a (3 * u + 1) then 1 else 2

private theorem pick_true {a : ℕ → Bool} {u : ℕ}
    (h : OneTrue (a (3 * u)) (a (3 * u + 1)) (a (3 * u + 2))) :
    a (3 * u + (pick a u).val) = true := by
  rcases h with ⟨h₀, -, -⟩ | ⟨h₀, h₁, -⟩ | ⟨h₀, h₁, h₂⟩ <;> simp [pick, *]

private theorem feasible_translate (g : GraphColoringInstance)
    (hg : GraphColoring.WellFormed g) :
    OneInThreeSatFeasible (translate g) ↔ (GraphColoring.Graph g).Colorable 3 := by
  obtain ⟨n, es, k⟩ := g
  have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hg.2 e he).1, (hg.2 e he).2.1, (hg.2 e he).2.2.1⟩
  rw [GraphColoring.Graph, colorable_iff_exists_colProper hb]
  change (∃ a : List Bool, a.length = 3 * (n + es.length) ∧
    ∀ c ∈ es.zipIdx.flatMap (fun p => block p.1.1 p.1.2 (n + p.2)),
      Hit (fun x => a.getD x false) c) ↔ _
  simp only [List.forall_mem_flatMap, List.forall_mem_zipIdx', hit_block]
  simp only [ColProper, List.forall_mem_iff_getElem]
  constructor
  · rintro ⟨a, -, ha⟩
    refine ⟨pick (fun x => a.getD x false), fun i hi he => ?_⟩
    obtain ⟨hu, hv, hj⟩ := ha i hi
    have hu' := pick_true (a := fun x => a.getD x false) (u := es[i].1) hu
    rw [he] at hu'
    have hv' := pick_true (a := fun x => a.getD x false) (u := es[i].2) hv
    specialize hj _ (pick (fun x => a.getD x false) es[i].2).isLt
    rw [hu', hv'] at hj
    simp [OneTrue] at hj
  · rintro ⟨f, hf⟩
    let paint (r j : ℕ) := if r < n then decide ((f r).val = j) else
      let e := es.getD (r - n) (0, 0)
      decide ((f e.1).val ≠ j ∧ (f e.2).val ≠ j)
    let a := (List.range (3 * (n + es.length))).map fun x => paint (x / 3) (x % 3)
    have readRow (r j : ℕ) (hr : r < n + es.length) (hj : j < 3) :
        a.getD (3 * r + j) false = paint r j := by
      unfold a
      rw [EmitSS.getD_map_range _ (by omega),
        show (3 * r + j) / 3 = r by omega, show (3 * r + j) % 3 = j by omega]
    have vertex (u : ℕ) (hu : u < n) :
        OneTrue (a.getD (3 * u + 0) false) (a.getD (3 * u + 1) false)
          (a.getD (3 * u + 2) false) := by
      have hr : u < n + es.length := by omega
      rw [readRow u 0 hr (by decide), readRow u 1 hr (by decide), readRow u 2 hr (by decide)]
      simp only [paint, hu, ite_true]
      have hc := (f u).isLt
      simp [OneTrue]
      omega
    refine ⟨a, by simp [a], fun i hi => ?_⟩
    obtain ⟨hu, hv, -⟩ := hb _ (List.getElem_mem hi)
    refine ⟨vertex _ hu, vertex _ hv, fun j hj => ?_⟩
    rw [readRow _ _ (by omega) hj, readRow _ _ (by omega) hj, readRow _ _ (by omega) hj]
    have hne : (f es[i].1).val ≠ (f es[i].2).val := fun h => hf i hi (Fin.ext h)
    simp [paint, hu, hv, OneTrue]
    grind

private theorem poly_triple {α : Type} [inst : BitstringEncoding α] {x y z : α → ℕ}
    (hx : PolyRaw x) (hy : PolyRaw y) (hz : PolyRaw z) :
    PolyRaw (fun p => triple (x p) (y p) (z p)) :=
  PolyRaw.cons (hx.pair (PolyRaw.const true)) (PolyRaw.cons (hy.pair (PolyRaw.const true))
    (PolyRaw.singleton (hz.pair (PolyRaw.const true))))

private theorem poly_block {α : Type} [inst : BitstringEncoding α] {u v t : α → ℕ}
    (hu : PolyRaw u) (hv : PolyRaw v) (ht : PolyRaw t) :
    PolyRaw (fun p => block (u p) (v p) (t p)) := by
  have x := PolyRaw.natMul (PolyRaw.const 3) hu
  have y := PolyRaw.natMul (PolyRaw.const 3) hv
  have z := PolyRaw.natMul (PolyRaw.const 3) ht
  have cols : PolyRaw (fun p : α × ℕ => triple (3 * u p.1 + p.2) (3 * v p.1 + p.2)
      (3 * t p.1 + p.2)) :=
    poly_triple ((PolyRaw.fst.comp x).natAdd PolyRaw.snd) ((PolyRaw.fst.comp y).natAdd PolyRaw.snd)
      ((PolyRaw.fst.comp z).natAdd PolyRaw.snd)
  have hcols := PolyRaw.listMap (f := fun p j =>
    triple (3 * u p + j) (3 * v p + j) (3 * t p + j)) (PolyRaw.const (List.range 3)) cols
  exact PolyRaw.cons (poly_triple x (x.natAdd (.const 1)) (x.natAdd (.const 2)))
    (PolyRaw.cons (poly_triple y (y.natAdd (.const 1)) (y.natAdd (.const 2))) hcols)

private theorem poly_body : PolyRaw (fun p : GraphColoringInstance × (ℕ × ℕ) × ℕ =>
    block p.2.1.1 p.2.1.2 (p.1.1 + p.2.2)) :=
  poly_block (PolyRaw.snd_fst.comp PolyRaw.fst) (PolyRaw.snd_fst.comp PolyRaw.snd)
    (PolyRaw.natAdd (PolyRaw.fst.comp PolyRaw.fst) PolyRaw.snd_snd)

private theorem poly_translate : PolyRaw translate := by
  have edges : PolyRaw (fun g : GraphColoringInstance => g.2.1) := PolyRaw.snd_fst
  have size : PolyRaw (fun g : GraphColoringInstance => 3 * (g.1 + g.2.1.length)) :=
    PolyRaw.natMul (PolyRaw.const 3) (PolyRaw.natAdd PolyRaw.fst (edges.comp PolyRaw.length))
  have formula := PolyRaw.listFlatMapIdx (α := GraphColoringInstance) (δ := ℕ × ℕ)
    (β := CNFClause) (f := fun g p => block p.1.1 p.1.2 (g.1 + p.2)) edges poly_body
  exact (size.pair formula).congr fun _ => rfl

/-- **3SAT reduces to 1-IN-3-SAT.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness* (1979), ONE-IN-THREE 3-SAT; T. J.
Schaefer, "The complexity of satisfiability problems" (1978). -/
public theorem sat3Dec_polyManyOneRed_oneInThreeSat :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec oneInThreeSatDec := by
  apply Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.CookLevin.Hardness.satDec_npHard sat3Dec sat3Dec_npComplete.1)
  obtain ⟨F, hF, henc⟩ := poly_translate
  refine ⟨F ∘ convF ∘ reduceCol, (isPolyTime_reduceCol.comp isPolyTime_convF).comp hF, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol]
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hw := wellFormed_target hr
  rw [Function.comp_apply, Function.comp_apply, hx, convF_encodeE, henc, Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true, and_iff_right hr]
  simp only [oneInThreeSatDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right (wellFormed_translate hw), feasible_translate _ hw, colorable_target_iff hb]

end MetaMathlibExt.Complexity.NPComplete.OneInThreeSat
